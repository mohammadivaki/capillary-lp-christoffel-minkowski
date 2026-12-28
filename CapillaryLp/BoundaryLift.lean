import CapillaryLp.LiftRegular
import CapillaryLp.OperatorIso

/-! # Even extensions with a prescribed Robin derivative -/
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


def evenPart (u : E n → ℝ) (x : E n) := (1/2:ℝ) * (u x + u (-x))

theorem evenPart_reg (hr : RangeCondition R α) (hu : Regular R α m u) :
    Regular R α m (evenPart u) := by
  have hn := hu.pre (G:=fun x => -x) hr (fun _ _ => contDiffAt_id.neg)
    (fun _ hx => by simpa using hx)
  exact (regular_smooth hr.high.le (f:=fun _ => (1/2:ℝ)) (fun _ _ => contDiffAt_const) m).mul
    (hu.add hn) hr.low

theorem evenPart_deriv (hu : Differentiable ℝ u) (x : E n) :
    fderiv ℝ (evenPart u) x x - evenPart u x =
      (1/2:ℝ) * (fderiv ℝ u x x - u x + (fderiv ℝ u (-x) (-x) - u (-x))) := by
  have hd := (hu (-x)).hasFDerivAt.comp x (hasFDerivAt_id x).neg
  have he := ((hu x).hasFDerivAt.add hd).const_smul (1/2:ℝ)
  rw [show fderiv ℝ (evenPart u) x = _ from he.fderiv]
  simp [evenPart]
  ring

theorem extend_normal (hr : RangeCondition R α) (hu : Regular R α (m+1) u) (he : EvenOn R u) :
    ∃ v, C2 R v ∧ Regular R α (m+2) v ∧ EvenOn R v ∧
      ∀ x, ‖x‖ = R → fderiv ℝ v x x - v x = u x := by
  obtain ⟨η,hη⟩ := cutoff_exists n hr.pos
  obtain ⟨g,hg,hgu,hgr⟩ := hu.extension hr.pos hr.low
  have hc : ContDiff ℝ 1 g := hg.of_le (by norm_cast; omega)
  let f := normalLift R η g
  have hf : Differentiable ℝ f := fun x => ((depth_cd n R).differentiable (by simp) x).mul
    (hη.mean_diff hc x)
  have ht := evenPart_reg hr (hη.regular hr hgr hg)
  obtain ⟨v,hv,hvf,hvr⟩ := ht.extension hr.pos hr.low
  have h2 : C2 R v := fun _ _ => (hv.of_le (by norm_cast; omega : (2:WithTop ℕ∞) ≤ ↑(m+2:ℕ))).contDiffAt
  refine ⟨v,h2,hvr,?_,?_⟩
  · intro x hx
    rw [hvf (show -x ∈ disk n R by simpa using hx),hvf hx]
    simp [evenPart,add_comm]
  intro x hx
  have hm := mem_disk.mpr hx.le
  have ha : Differentiable ℝ (evenPart f) :=
    differentiable_const _ |>.mul (hf.add (hf.comp differentiable_id.neg))
  rw [disk_deriv_eq hr.pos hm (h2.diff hm) (ha x) hvf,hvf hm,evenPart_deriv hf,
    hη.lift_robin hr.pos hc hx,hη.lift_robin hr.pos hc (show ‖-x‖ = R by simpa using hx),
    hgu hm,hgu (show -x ∈ disk n R by simpa using hm),he _ hm]
  ring

theorem OperatorData.lift (h : OperatorData R A B) (hr : RangeCondition R α)
    (hu : Regular R α (m+1) u) (he : EvenOn R u) :
    ∃ v, C2 R v ∧ Regular R α (m+2) v ∧ EvenOn R v ∧
      ∀ x, ‖x‖ = R → boundaryOp B v x = u x := by
  have hf := hu.div (regular_smooth hr.high.le h.factor _) hr.low (fun _ hx => (h.pos _ hx).ne')
  have hg : EvenOn R (fun x => u x / B x) := fun x hx => by simp only [he x hx,h.parity x hx]
  obtain ⟨v,hv,hrv,hev,hs⟩ := extend_normal hr hf hg
  refine ⟨v,hv,hrv,hev,fun x hx => ?_⟩
  rw [boundaryOp,hs x hx,mul_div_cancel₀ _ (h.pos _ (mem_disk.mpr hx.le)).ne']


end CapillaryLp.DiskSpace

