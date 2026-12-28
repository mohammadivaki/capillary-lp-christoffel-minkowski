import CapillaryLp.HolderSigma
import CapillaryLp.FourthIso

/-! # The Fréchet derivative of the elementary symmetric function -/
noncomputable section

open Set Metric Filter Topology TauCeti
open scoped NNReal RealInnerProductSpace ContDiff

namespace CapillaryLp.DiskSpace

variable {ι : Type} {n : ℕ} {R : ℝ} {α : ℝ≥0} {x y : E n}
    {X Y Z : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {f f' : E n → X} {g : E n → Y} {D : E n → E n →L[ℝ] X} {m j : ℕ}
    {u v : E n → ℝ} {a b : E n}

open HolderModel

variable {M : HolderModel n R α (m+2) ℝ} {N : HolderModel n R α m ℝ}
    {J : HolderModel n R α (m+1) ℝ} {k : ℕ} {F G : X → E n → ℝ}

variable {S : M.Even → N.Even} {z z₀ : M.Even} {φ : E n → ℝ}

def EvaluatesSigma (M : HolderModel n R α (m+2) ℝ) (N : HolderModel n R α m ℝ)
    (k : ℕ) (S : M.Even → N.Even) : Prop :=
  ∀ z u, C2 R u → EqOn (M.function z) u (disk n R) →
    EqOn (N.function (S z)) (sigma k (CapillaryLp.lift u)) (disk n R)

theorem function_line (hu : EqOn (M.function z₀) u (disk n R))
    (hv : EqOn (M.function z) v (disk n R)) (t : ℝ) :
    EqOn (M.function (z₀+t • z)) (u+t • v) (disk n R) := by
  intro x hx
  rw [← M.atPoint_apply ⟨x,hx⟩,map_add,map_smul,M.atPoint_apply,M.atPoint_apply,
    hu hx,hv hx,Pi.add_apply,Pi.smul_apply]

theorem EvaluatesSigma.deriv (h : EvaluatesSigma M N k S) (hd : ContDiff ℝ ∞ S)
    (hk : k ≤ n) (hu : C2 R u) (hv : C2 R v) (he : EqOn (M.function z₀) u (disk n R))
    (he' : EqOn (M.function z) v (disk n R)) :
    EqOn (N.function (fderiv ℝ S z₀ z))
      (linearOp (sigmaOperator k (CapillaryLp.lift u)) (CapillaryLp.lift v)) (disk n R) := by
  intro x hx
  let g (t : ℝ) := z₀ + t • z
  have hg : HasDerivAt g z 0 := affine_deriv _ _
  have hs : HasFDerivAt S (fderiv ℝ S z₀) (g 0) := by
    rw [show g 0 = z₀ by simp [g]]
    exact (hd.differentiable (by simp) _).hasFDerivAt
  have ht := (N.atPoint ⟨x,hx⟩).hasFDerivAt.comp_hasDerivAt 0 (hs.comp_hasDerivAt 0 hg)
  rw [← N.atPoint_apply ⟨x,hx⟩]
  refine ht.unique ((spherical_variation hk (hu _ hx) (hv _ hx)).congr_of_eventuallyEq ?_)
  filter_upwards with t
  rw [Function.comp_apply,Function.comp_apply,N.atPoint_apply]
  exact h _ _ (fun _ hy => (hu _ hy).add ((hv _ hy).const_smul t)) (function_line he he' t) hx

theorem EvaluatesSigma.deriv_at_support (h : EvaluatesSigma M N k S) (hd : ContDiff ℝ ∞ S)
    (hk : k ≤ n) (hu : C2 R u) (hv : C2 R v) (he : EqOn (M.function z₀) (support u) (disk n R))
    (he' : EqOn (M.function z) v (disk n R)) :
    EqOn (N.function (fderiv ℝ S z₀ z))
      (linearOp (sigmaOperator k u) (CapillaryLp.lift v)) (disk n R) := by
  have hh := h.deriv hd hk (fun _ hx => support_cd2 (hu _ hx)) hv he he'
  rwa [lift_support] at hh

end CapillaryLp.DiskSpace

