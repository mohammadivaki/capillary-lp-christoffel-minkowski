import CapillaryLp.OperatorIso
import CapillaryLp.Level

/-! # The linearization of the elementary symmetric function at a smooth cap -/
noncomputable section

open Set Metric Filter Topology TauCeti
open scoped NNReal RealInnerProductSpace ContDiff

namespace CapillaryLp.DiskSpace

variable {ι : Type} {n : ℕ} {R : ℝ} {α : ℝ≥0} {x y : E n}
    {X Y Z : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {f f' : E n → X} {g : E n → Y} {D : E n → E n →L[ℝ] X} {m j : ℕ}
    {u v : E n → ℝ} {a b : E n}

open Matrix HolderModel
open scoped Matrix.Norms.Elementwise

variable {A : E n → DualMat n} {B : E n → ℝ} {k : ℕ}


def sigmaFactor (k : ℕ) (x : E n) := (n.choose k:ℝ) * w x ^ (n+2)
def sigmaOperator (k : ℕ) (u : E n → ℝ) (x : E n) : DualMat n :=
  sigmaFactor k x • principalMD k (Hess u x,Hess w x)
def conormalFactor (R : ℝ) (x : E n) := w x / R

theorem sigmaFactor_pos (hk : k ≤ n) (x : E n) : 0 < sigmaFactor k x :=
  mul_pos (by exact_mod_cast Nat.choose_pos hk) (pow_pos (w_pos x) _)

theorem sigmaFactor_cd (n k : ℕ) : ContDiff ℝ ∞ (sigmaFactor (n:=n) k) :=
  contDiff_const.mul (w_smooth.pow _)

theorem sigmaOperator_apply (hk : k ≤ n) (u : E n → ℝ) (x : E n) (H : Mat n) :
    sigmaOperator k u x H = sigmaFactor k x *
      ((k:ℝ) * slot k (Hess u x) (Hess w x) H) := by
  change sigmaFactor k x * fderiv ℝ (fun A => md k A (Hess w x)) (Hess u x) H = _
  rw [D_md_left hk]

private theorem scale_operator {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {f : E n → Y} (hf : ContDiffAt ℝ ∞ f x) (hg : ContDiffAt ℝ ∞ u x) :
    ContDiffAt ℝ ∞ (fun z => u z • f z) x := hg.smul hf

theorem sigmaOperator_data (hR : 0 < R) (hu : Smooth R u) (he : EvenOn R u) (k : ℕ) :
    OperatorData R (sigmaOperator k u) (conormalFactor R) := by
  have hw : Smooth R (w (n:=n)) := fun _ _ => w_smooth.contDiffAt
  refine ⟨?_,?_,fun _ _ => w_smooth.contDiffAt.div_const _,fun x _ => div_pos (w_pos x) hR,
    fun x _ => by simp [conormalFactor]⟩
  · intro x hx
    have hc := (principalMD_cd k n).contDiffAt.comp x
      ((hu.hessian _ hx).prodMk (hw.hessian _ hx))
    exact scale_operator (Y:=DualMat n) hc (sigmaFactor_cd n k).contDiffAt
  intro x hx
  simp only [sigmaOperator,sigmaFactor,w_neg,hess_even hR hu.reg he hx,
    hess_even hR (w_reg n R) (fun y _ => w_neg y) hx]

theorem sigmaOperator_principal (hr : RangeCondition R α)
    (hu : Smooth R u) (he : EvenOn R u) (hc : Cap R u) (hk : 1 ≤ k) (hkn : k < n) :
    PrincipalPart R α (sigmaOperator k u) := by
  have hd := sigmaOperator_data hr.pos hu he k
  refine ⟨(regular_smooth hr.high.le hd.smooth 0).holds,?_,?_⟩
  · intro x hx b hb
    rw [sigmaOperator_apply hkn.le]
    exact mul_pos (sigmaFactor_pos hkn.le x) (mul_pos (by positivity)
      (slot_pos_outer hk hkn (hc.Hess_posDef hx) (Hess_w_pos x) hb))
  intro x hx H
  have hn := outer_ne hr.pos (show x ∈ outer n R from hx.ge)
  have ht := slot_mirror hn k (Hess u x) (Hess (model R) x) H
  have hm := model_cap n R
  rw [Hess_mirror hr.pos hc.reg hc.robin hx,Hess_mirror hr.pos hm.reg hm.robin hx,Hess_model R] at ht
  rw [sigmaOperator_apply hkn.le,sigmaOperator_apply hkn.le,ht]

theorem boundary_spherical (hR : 0 < R) (hu : DifferentiableAt ℝ u x) :
    boundaryOp (conormalFactor R) (CapillaryLp.lift u) x =
      fderiv ℝ u x (mu R x) - R⁻¹ * u x := by
  have hh := mu_height hR hu
  unfold height at hh
  rw [boundaryOp,conormalFactor]
  field_simp
  linarith


end CapillaryLp.DiskSpace

