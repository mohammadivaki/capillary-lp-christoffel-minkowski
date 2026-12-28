import CapillaryLp.OrbitFamily
import CapillaryLp.HolderParameter
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension

/-! # The angular derivative as a map into a Hölder space -/
noncomputable section

open Set Metric Filter Topology TauCeti
open scoped NNReal RealInnerProductSpace ContDiff

namespace CapillaryLp.DiskSpace

variable {n : ℕ} {R : ℝ} {α β : ℝ≥0} {x y : E n}

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] {m : ℕ}
    {U : X → Solution n R α} {O : X → End n} {u : E n → ℝ}
    {v : Solution n R α} {b : H n R α (E n)} {t : X} {T : End n}

def angularEval (z : Form n × E n) := z.1 z.2

theorem angular_eval_smooth : ContDiff ℝ ∞ (angularEval (n:=n)) :=
  contDiff_fst.clm_apply contDiff_snd

def gradientAction (b : H n R α (E n)) (v : Solution n R α) (T : End n) :=
  post angularEval (HolderSpace.prodMkL (gradL v.val,applyTo b T))

theorem gradientAction_apply (v : Solution n R α) (T : End n) (p : disk n R) :
    gradientAction b v T p = (v.val p).2.1 (T (b p)) := by
  unfold gradientAction
  rw [(post_smooth (G:=angularEval) (f:=HolderSpace.prodMkL (gradL v.val,applyTo b T))
    (fun _ => Eventually.of_forall fun _ => angular_eval_smooth.contDiffAt)).2.self_of_nhds p]
  simp only [HolderSpace.prodMkL_apply,angularEval,gradL_apply,applyTo_eq]

def velocity (b : H n R α (E n)) (v : Solution n R α) : End n →L[ℝ] H n R α ℝ :=
  LinearMap.toContinuousLinearMap {
    toFun := gradientAction b v
    map_add' := by
      intro A B
      exact HolderSpace.ext fun p => by simp [gradientAction_apply]
    map_smul' := by
      intro c A
      exact HolderSpace.ext fun p => by simp [gradientAction_apply] }

theorem velocity_smooth (b : H n R α (E n)) : ContDiff ℝ ∞ (velocity b) := by
  rw [contDiff_clm_apply_iff]
  intro T
  have hc : ContDiff ℝ ∞ (post (α:=α) (X:=disk n R) (angularEval (n:=n))) :=
    contDiff_iff_contDiffAt.mpr fun _ => (post_smooth (G:=angularEval) fun _ =>
      Eventually.of_forall fun _ => angular_eval_smooth.contDiffAt).1
  exact hc.comp (HolderSpace.prodMkL.contDiff.comp
    ((gradL.contDiff.comp (space n R α).subtypeL.contDiff).prodMk contDiff_const))

theorem velocity_apply (hR : 0 < R) (hb : ∀ p : disk n R, b p = p) (v : Solution n R α)
    (T : End n) (p : disk n R) : velocity b v T p = fderiv ℝ (lift v) p (T p) := by
  change gradientAction b v T p = _
  rw [gradientAction_apply,hb,jet_at hR]

def transposeEnd (n : ℕ) : End n →L[ℝ] End n :=
  LinearMap.toContinuousLinearMap {
    toFun := fun T => T.adjoint
    map_add' := by intros; simp
    map_smul' := by intros; simp }

theorem Ortho.transpose_right (h : Ortho T) (x : E n) : T (transposeEnd n T x) = x := by
  have hi : Function.Injective T := by
    intro a b he
    exact dist_eq_zero.mp (by rw [← h.dist_eq,he,dist_self])
  have hs := (LinearMap.injective_iff_surjective (f:=T.toLinearMap)).mp hi
  obtain ⟨y,rfl⟩ := hs x
  change T (T.adjoint (T y)) = T y
  apply congrArg T
  exact ext_inner_right ℝ fun a => by rw [ContinuousLinearMap.adjoint_inner_left,h _ _]

theorem velocity_rotated (hR : 0 < R) (hb : ∀ p : disk n R, b p = p) (h : Ortho T)
    (he : EqOn (lift v) (u ∘ T) (disk n R)) (hu : C2 R u)
    (A : End n) (p : disk n R) :
    velocity b v (transposeEnd n T ∘L A) p = fderiv ℝ u (T p) (A p) := by
  rw [velocity_apply hR hb,disk_deriv_eq hR p.2 ((lift_c2 hR _).diff p.2)
    ((h.reg hu).diff p.2) he,fderiv_comp _ (hu.diff (h.mem p.2)) T.differentiableAt,
    T.hasFDerivAt.fderiv,ContinuousLinearMap.comp_apply,ContinuousLinearMap.comp_apply,
    h.transpose_right]

end CapillaryLp.DiskSpace

