import CapillaryLp.HigherEstimates

/-! # Uniform Hölder bounds for every exponent up to one -/
noncomputable section

open Set Metric Filter Topology
open scoped RealInnerProductSpace ContDiff

namespace CapillaryLp

variable {n : ℕ} {R : ℝ} {u v : E n → ℝ} {x y : E n}

variable {S T Ω : Set (E n)} {F G : E n → E n} {f g : E n → ℝ} {θ : ℝ} {k : ℕ}

open MeasureTheory

variable {p : ℝ} {φ s : E n → ℝ} {Γ : Set (E (n+1))} {X : E n → Space n}

open scoped NNReal
variable {α B C : ℝ≥0} {J : Set ℝ} {Q : ℝ → ℝ} {Φ : ℝ → E n → ℝ}
  {q : ℝ} {m i : ℕ}

def DerivativeBounds (R : ℝ) (α B : ℝ≥0) (m : ℕ) (s : E n → ℝ) : Prop :=
  ∀ i ≤ m, HolderOnWith B α (iteratedFDerivWithin ℝ i s (disk n R)) (disk n R) ∧
    ∀ x ∈ disk n R, ‖iteratedFDerivWithin ℝ i s (disk n R) x‖ ≤ B

theorem DerivativeBounds.congr (h : DerivativeBounds R α B m u) (he : EqOn u v (disk n R)) :
    DerivativeBounds R α B m v := by
  intro i hi
  have hd : EqOn (iteratedFDerivWithin ℝ i u (disk n R)) (iteratedFDerivWithin ℝ i v (disk n R))
      (disk n R) := fun _ hx => iteratedFDerivWithin_congr he hx i
  exact ⟨(h i hi).1.congr hd,fun x hx => by rw [← hd hx]; exact (h i hi).2 _ hx⟩

theorem iterated_holder (hR : 0 < R) (hu : Smooth R u) (ha : α ≤ 1)
    (hb : ∀ x ∈ disk n R, ‖iteratedFDeriv ℝ i u x‖ ≤ B)
    (hc : ∀ x ∈ disk n R, ‖iteratedFDeriv ℝ (i+1) u x‖ ≤ C) :
    HolderOnWith (C+2*B) α (iteratedFDerivWithin ℝ i u (disk n R)) (disk n R) := by
  have hl : LipschitzOnWith C (iteratedFDeriv ℝ i u) (disk n R) := by
    refine (disk_convex n R).lipschitzOnWith_of_nnNorm_fderiv_le
      (fun x hx => (hu _ hx).differentiableAt_iteratedFDeriv (by simp)) ?_
    intro x hx
    apply NNReal.coe_le_coe.mp
    rw [coe_nnNorm,norm_fderiv_iteratedFDeriv]
    exact hc _ hx
  exact (hl.holderOnWith_of_norm_le hb ha).congr fun x hx =>
    (iteratedFDerivWithin_eq_iteratedFDeriv (disk_unique n hR)
      ((hu x hx).of_le (by simp)) hx).symm

theorem smooth_support (hu : Smooth R u) : Smooth R (support u) :=
  fun x hx => (hu _ hx).div w_smooth.contDiffAt (w_pos x).ne'

theorem SmoothPath.every (h : SmoothPath R p J Q Φ) (hR : 0 < R)
    (hk : 1 ≤ k) (hkn : k < n) (hp : p < k+1) (m : ℕ) :
    ∃ B : ℝ≥0, 0 < B ∧ ∀ t ∈ J, ∀ u, Solves R k (Q t) (Φ t) u → EvenOn R u → Smooth R u →
      ∀ α : ℝ≥0, α ≤ 1 → DerivativeBounds R α B m (support u) := by
  obtain ⟨β,_,_,hb⟩ := h.estimates hR hk hkn hp
  choose K C hc using hb
  let D (i : ℕ) := C (i+1) + 2*C i
  let B := 1 + (Finset.range (m+1)).sup D
  refine ⟨B,by unfold B; positivity,?_⟩
  intro t ht u hu he hs α ha i hi
  have hD : D i ≤ B := le_trans (Finset.le_sup (f:=D)
    (Finset.mem_range.mpr (by omega))) (le_add_of_nonneg_left zero_le_one)
  have he' (i : ℕ) := (hc i _ ht _ hu he hs).2
  have hd : C i ≤ B := by
    refine le_trans ?_ hD
    unfold D
    exact le_trans (by rw [two_mul]; exact le_add_of_nonneg_right (by positivity) : C i ≤ 2*C i)
      (le_add_of_nonneg_left (by positivity))
  have hi' := iterated_holder hR (smooth_support hs) ha (he' i) (he' (i+1))
  refine ⟨HolderOnWith.of_dist_le fun _ hx _ hy =>
    (hi'.dist_le hx hy).trans (mul_le_mul_of_nonneg_right (NNReal.coe_le_coe.mpr hD)
      (by positivity)),?_⟩
  intro x hx
  rw [iteratedFDerivWithin_eq_iteratedFDeriv (disk_unique n hR)
    ((smooth_support hs _ hx).of_le (by simp)) hx]
  exact (he' i _ hx).trans (NNReal.coe_le_coe.mpr hd)

end CapillaryLp

