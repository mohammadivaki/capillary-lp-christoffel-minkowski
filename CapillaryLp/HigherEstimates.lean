import CapillaryLp.SmoothPath
import CapillaryLp.Problem

/-! # Proposition 4.2 -/
noncomputable section

open Set Metric Filter Topology
open scoped RealInnerProductSpace ContDiff

namespace CapillaryLp

variable {n : ℕ} {R : ℝ} {u v : E n → ℝ} {x y : E n}

open Matrix
open scoped Matrix.Norms.Elementwise


variable {k : ℕ} {p t δ M : ℝ} {S : Set ℝ} {Q : ℝ → ℝ} {Φ : ℝ → E n → ℝ}

open DiskSpace
open scoped NNReal


theorem SmoothPath.estimates (h : SmoothPath R p S Q Φ) (hR : 0 < R)
    (hk : 1 ≤ k) (hkn : k < n) (hp : p < k+1) :
    ∃ α : ℝ≥0, 0 < α ∧ α < 1 ∧ ∀ m : ℕ, ∃ K C : ℝ≥0, ∀ t ∈ S, ∀ u,
      Solves R k (Q t) (Φ t) u → EvenOn R u → Smooth R u →
        HolderOnWith K α (iteratedFDeriv ℝ m (support u)) (disk n R) ∧
        ∀ x ∈ disk n R, ‖iteratedFDeriv ℝ m (support u) x‖ ≤ C := by
  let I := {i : PathSolution R k S Q Φ // Smooth R i.u}
  obtain ⟨α,ha⟩ := h.high (U:=fun i : I => i.1.u) (T:=fun i => i.1.t)
    hR hk hkn hp (fun i => i.1.mem) (fun i => i.1.sol) (fun i => i.1.even) (fun i => i.2)
  refine ⟨α,ha.range.low,ha.range.high,fun m => ?_⟩
  obtain ⟨K,C,hh⟩ := ha.support_bound m
  exact ⟨K,C,fun t ht u hu he hs => hh ⟨⟨t,u,ht,hu,he,fun _ hx => (hs _ hx).of_le (by simp)⟩,hs⟩⟩

/-- Uniform bounds in the global chart, through order `m`, including the rim. -/
theorem proposition_4_2 {φ : E n → ℝ} {θ : ℝ} (hθ : Acute θ)
    (hk : 1 ≤ k) (hkn : k < n) (hp : p < k+1)
    (hφ : Smooth (Real.tan θ) φ) (hpos : Positive (Real.tan θ) φ) (m : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ q ∈ Icc 1 p, ∀ X, GeometricSolution θ k q φ X →
      ∀ j ≤ m, ∀ x ∈ disk n (Real.tan θ), ‖iteratedFDeriv ℝ j (sphericalSupport X) x‖ ≤ C := by
  have h : SmoothPath (Real.tan θ) p (Icc 1 p) id (fun _ => φ) :=
    ⟨constant_path hφ.reg hpos p,fun _ _ => contDiffAt_id,
      fun t _ x hx => (hφ _ hx).comp (t,x) contDiffAt_snd⟩
  obtain ⟨α,_,_,he⟩ := h.estimates hθ.tan_pos hk hkn hp
  choose K C hc using he
  refine ⟨1 + ↑((Finset.range (m+1)).sup C),by positivity,?_⟩
  intro q hq X hX j hj x hx
  have ha := hc j q hq (affineSupport X) (hX.solves (by omega) hθ hkn.le)
    (affine_even hX.even) hX.gauss.affine_smooth
  have hb : C j ≤ (Finset.range (m+1)).sup C :=
    Finset.le_sup (f:=C) (Finset.mem_range.mpr (by omega))
  exact (ha.2 _ hx).trans ((NNReal.coe_le_coe.mpr hb).trans (le_add_of_nonneg_left zero_le_one))


end CapillaryLp

