import CapillaryLp.LLNKernelBoundary
import CapillaryLp.LLNKernelOblique
import CapillaryLp.LLNKernelInterior

/-! # The uniform kernel estimate for the shifted operator -/
noncomputable section

open Set Metric Filter Topology TauCeti
open scoped NNReal RealInnerProductSpace ContDiff Matrix.Norms.Elementwise

namespace CapillaryLp.DiskSpace.LLN

open HolderModel

variable {ι : Type} {n m : ℕ} {R : ℝ} {α : ℝ≥0}
    {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]

namespace Kernel

variable {s p : ℕ → ℝ} {d : ℝ} {U Y G : ℕ → E n → ℝ} {A : ℕ → E n → DualMat n}


variable {l L : ℝ}

/-- The order-three scalar Robin estimate used in the proof. -/
def ThirdEstimate (n : ℕ) (R : ℝ) (α : ℝ≥0) (l L d : ℝ) :=
  ∀ (A : ℕ → E n → DualMat n) (U G : ℕ → E n → ℝ),
    (∀ i x, x ∈ disk n R → EllipticBounds l L (A i x)) →
    UniformRegular R α 2 A → (∀ i, ContDiff ℝ 2 (A i)) →
    (∀ i, C4 R (U i)) → (∀ i, Regular R α 4 (U i)) →
    UniformRegular R α 1 (principalTrace A U) → UniformRegular R α 2 G →
    (∀ i x, ‖x‖ = R → fderiv ℝ (U i) x (d • x) + U i x = G i x) →
    UniformRegular R α 3 U

/-- A solution of the homogeneous fourth-order system. -/
structure Null (R d t : ℝ) (B : E n → DualMat n) (u : E n → ℝ) : Prop where
  interior : ∀ x ∈ disk n R, P₁ B t u x = 0
  normal : ∀ x, ‖x‖ = R → P₂ R B u x = 0
  oblique : ∀ x, ‖x‖ = R → P₃ R (fun y => d • y) t u x = 0

theorem regular_smul {u : E n → ℝ} (hu : Regular R α m u) (b : ℝ) :
    Regular R α m (b • u) := hu.linear (b • ContinuousLinearMap.id ℝ ℝ)

theorem gain (hn : 2 ≤ n) (hr : RangeCondition R α)
    (hd : 0 < d) (hl : 0 < l) (h : Scale α s p)
    (hs : ThirdEstimate n R α l L d)
    (hell : ∀ i x, x ∈ disk n R → EllipticBounds l L (A i x))
    (hA : UniformRegular R α 2 A) (ha : ∀ i, ContDiff ℝ 2 (A i))
    (hea : ∀ i x, x ∈ disk n R → A i (-x) = A i x)
    (hu : ∀ i, C4 R (U i)) (hur : ∀ i, Regular R α 4 (U i))
    (heu : ∀ i, EvenOn R (U i)) (hU : UniformRegular R α 3 U)
    (hp : ∀ i, Null R d (s i ^ 2) (A i) (U i)) :
    UniformRegular R α 3 (fun i => p i • U i) := by
  let Y := principalTrace A U
  have he (i : ℕ) : EvenOn R (Y i) := by
    intro x hx
    unfold Y principalTrace
    rw [hea _ _ hx,hess_even hr.pos (hu i).c3.c2 (heu i) hx]
  obtain ⟨hy,hY,hf,G,hg,hb,hb'⟩ := interior_equations (s:=s) hn hr hA ha hu hU
    (fun i => (hp i).interior) (fun i => (hp i).normal)
  have hy₀ : Bound R s Y := by
    have hh := neumann_bound hr.pos h.ge (fun _ => one_pos) h.ge hy (bound_uniform hf.uniform)
      (bound_uniform hg.uniform) hb
    exact hh.mono (fun _ => by rw [mul_one])
  have hg₀ := robin_bound hr h.ge hu hU.down (fun i => (hp i).oblique)
  have hu₀ := bound_oblique hn hr.pos hl hell hd h.ge
    (fun i => (hu i).c3.c2) hy₀ hg₀
  have hh := gain_two hr h hu hU hu₀
  have h₁ := neumann_gain hn hr h hy he hY hf hg (bound_scale (hb' _ hh).uniform) hb
  obtain ⟨Z,hZ,hz⟩ := robin_gain (by omega : 0 < n) hr h.ge hu (power_down h.one hh)
    (fun i => (hp i).oblique)
  refine hs A _ Z hell hA ha (fun i x hx => contDiffAt_const.smul (hu i x hx))
    (fun i => regular_smul (hur i) _) (h₁.congr ?_) hZ hz
  intro i x hx
  simp only [principalTrace,Pi.smul_apply,Hess_smul ((hu i).c3.c2 x hx),map_smul]

end Kernel

end CapillaryLp.DiskSpace.LLN
