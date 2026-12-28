import CapillaryLp.LLNPrincipalField

/-! # Dependence on the second derivatives of the support -/
noncomputable section

open Set Metric Filter Topology TauCeti Matrix
open scoped NNReal RealInnerProductSpace ContDiff Matrix.Norms.Elementwise

namespace CapillaryLp.DiskSpace.LLN

open Wide

variable {n k : ℕ} {R θ : ℝ} {α : ℝ≥0} {x : E n}
    {M : HolderModel n R α 4 ℝ} {N : HolderModel n R α 2 ℝ}

/-- The terms involving the value and the gradient of the support. -/
def lowerHessian (x : E n) (a : ℝ) (p : E n →L[ℝ] ℝ) : Mat n :=
  Matrix.of fun i j =>
    w x * p (D2V changeChart x (e i) (e j)) +
    fderiv ℝ w x (e i) * p (fderiv ℝ changeChart x (e j)) +
    fderiv ℝ w x (e j) * p (fderiv ℝ changeChart x (e i)) +
    D2 w x (e i) (e j) * a

def chartHessian (x : E n) (a : ℝ) (p : E n →L[ℝ] ℝ) (H : Mat n) : Mat n :=
  lowerHessian x a p + w x • conjugate (fderiv ℝ changeChart x) H

theorem hessian_lift_chart {u : E n → ℝ} (hu : ContDiffAt ℝ 2 u (changeChart x)) :
    Hess (CapillaryLp.lift (u ∘ changeChart)) x =
      chartHessian x (u (changeChart x)) (fderiv ℝ u (changeChart x)) (Hess u (changeChart x)) := by
  have hc : ContDiffAt ℝ 2 changeChart x := (changeChart_smooth x).of_le (by simp)
  ext i j
  unfold CapillaryLp.lift
  rw [Hess_apply,D2_mul (w_cd2 x) (hu.comp _ hc),D2_comp hu hc,
    fderiv_comp _ (cd2_diff hu) (cd2_diff hc),chartHessian,Matrix.add_apply,Matrix.smul_apply,
    conjugate_apply,mat_congr_entry,form_Hess hu,(hu.isSymmSndFDerivAt (by simp)).eq]
  simp only [lowerHessian,of_apply,Function.comp_apply,ContinuousLinearMap.comp_apply,smul_eq_mul]
  ring

theorem chartHessian_derivative (k : ℕ) (x : E n) (a t : ℝ)
    (p : E n →L[ℝ] ℝ) (H : Mat n) :
    HasFDerivAt (fun D => jetValue k x (chartHessian x a p D) - t)
      (chartSymbol k (x,chartHessian x a p H)) H := by
  let T := conjugate (fderiv ℝ changeChart x)
  let B := chartHessian x a p H
  have hd : HasFDerivAt (fun D => T (D - H)) T H :=
    T.hasFDerivAt.comp H ((hasFDerivAt_id (𝕜:=ℝ) H).sub_const H)
  have he : T (H - H) = 0 := by simp
  have hv := jetSymbol_hasFDerivAt k x B t
  rw [← he] at hv
  have h := hv.comp H hd
  refine h.congr_of_eventuallyEq (Eventually.of_forall fun D => ?_)
  change jetValue k x (chartHessian x a p D) - t = jetValue k x (B + w x • T (D - H)) - t
  simp only [B,chartHessian,map_sub,smul_sub,T]
  congr 2
  abel

theorem affineA_derivative (O : Operators M N k) {s : M.Even} {u : E n → ℝ}
    (hu : C2 R (u ∘ changeChart)) (he : EqOn (M.function s) (u ∘ changeChart) (disk n R))
    (hx : x ∈ disk n R) (hd : ContDiffAt ℝ 2 u (changeChart x)) (t : ℝ) :
    HasFDerivAt (fun D => jetValue k x
      (chartHessian x (u (changeChart x)) (fderiv ℝ u (changeChart x)) D) - t)
      (affineA O s x) (Hess u (changeChart x)) := by
  have hv : C2 R (CapillaryLp.lift (u ∘ changeChart)) :=
    fun y hy => (w_cd2 y).mul (hu y hy)
  rw [affineA,matrixField_eq M O.range.pos (O.affine_eq he) hv hx,hessian_lift_chart hd]
  exact chartHessian_derivative _ _ _ _ _ _

section Composition

variable {ι X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] {m : ℕ} {r : ℝ}
  {F : ι → E n → X} {g : E n → E n}

omit [NormedSpace ℝ X] in
private theorem uniform_pre (h : Uniform α F (disk n R)) (hg : Smooth r g)
    (hm : MapsTo g (disk n r) (disk n R)) :
    Uniform α (fun i => F i ∘ g) (disk n r) := by
  obtain ⟨K,M,hF⟩ := h
  obtain ⟨L,hL⟩ := (UniformRegular.smooth (ι:=Unit) hg 0).uniform.holder
  refine ⟨K * L ^ (α:ℝ),M,fun i => ⟨?_,fun _ hx => (hF i).2 _ (hm hx)⟩⟩
  simpa only [mul_one] using (hF i).1.comp (hL ()) hm

theorem uniformRegular_pre [FiniteDimensional ℝ X] (h : UniformRegular R α m F)
    (ha : 0 < α) (ha' : α ≤ 1) (hg : Smooth r g)
    (hm : MapsTo g (disk n r) (disk n R)) :
    UniformRegular r α m (fun i => F i ∘ g) := by
  induction m generalizing X with
  | zero => exact uniform_pre h.uniform hg hm
  | succ m ih =>
    obtain ⟨hF,L,hL,hd⟩ := h
    have hc := ih hL
    have hD : UniformRegular r α m (fun _ : ι => fderiv ℝ g) :=
      UniformRegular.fixed (regular_smooth ha' (smooth_d hg) m) ha
    have hP : ContDiff ℝ ∞ (fun z : (E n →L[ℝ] X) × (E n →L[ℝ] E n) => z.1.comp z.2) :=
      contDiff_fst.clm_comp contDiff_snd
    refine ⟨uniform_pre hF hg hm,_,(hc.prod hD).post hP,fun i y hy => ?_⟩
    exact (hd i (g y) (hm hy)).comp y
      ((hg y hy).differentiableAt (by simp)).hasFDerivAt.hasFDerivWithinAt hm

end Composition

end CapillaryLp.DiskSpace.LLN
