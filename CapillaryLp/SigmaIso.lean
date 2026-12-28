import CapillaryLp.SigmaOperator
import CapillaryLp.HomogeneousIso
import CapillaryLp.LinearIso

/-! # The second-order isomorphism -/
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


structure Background (R : ℝ) (k : ℕ) (u : E n → ℝ) : Prop where
  low : 1 ≤ k
  high : k < n
  smooth : Smooth R u
  cap : Cap R u
  pos : Positive R u
  even : EvenOn R u

namespace Background

theorem kernel (h : Background R k u) (hR : 0 < R)
    (v : E n → ℝ) (hv : C2 R v) (he : EvenOn R v) (hr : Robin R v)
    (hz : EqOn (linearOp (sigmaOperator k u) v) 0 (disk n R)) :
    EqOn v 0 (disk n R) := by
  apply linear_kernel (a:=0) hR h.low h.high h.cap h.pos (model_cap n R)
    (model_positive n hR) hv hr he le_rfl (by exact_mod_cast (show 0 < k from h.low))
  intro x hx
  have hh := hz hx
  rw [linearOp,sigmaOperator_apply h.high.le,Pi.zero_apply] at hh
  rw [zero_mul,zero_mul,sub_zero,mixedVariation,Hess_model]
  exact (mul_eq_zero.mp hh).resolve_left (sigmaFactor_pos h.high.le _).ne'

theorem solve (h : Background R k u) (hr : RangeCondition R α)
    (f : E n → ℝ) (hf : Regular R α 0 f) (he : EvenOn R f) :
    ∃ v, C2 R v ∧ Regular R α 2 v ∧ EvenOn R v ∧ Robin R v ∧
      EqOn (linearOp (sigmaOperator k u) v) f (disk n R) := by
  obtain ⟨U,hU⟩ := bundle_c3 (α:=α) hr.high.le
    (fun _ hx => (h.smooth _ hx).of_le (by simp)) h.cap.robin h.even
  obtain ⟨W,hW⟩ := exists_model (R:=R) n hr.high.le
  have hu := strict_of_eq hr.pos h.cap h.pos hU
  have hw := strict_of_eq hr.pos (model_cap n R) (model_positive n hr.pos) hW
  have hI : RegularInput k ((0,W),U) := ⟨hu,hw,le_rfl,by
    change (0:ℝ) < k
    exact_mod_cast (show 0 < k from h.low)⟩
  let g (x : E n) := f x / sigmaFactor k x
  have hg : Regular R α 0 g := hf.div (regular_smooth hr.high.le
    (fun _ _ => (sigmaFactor_cd n k).contDiffAt) _) hr.low
      (fun x _ => (sigmaFactor_pos h.high.le x).ne')
  have he' : EvenOn R g := fun x hx => by simp [g,he _ hx,sigmaFactor]
  obtain ⟨K,hK⟩ := hg.holds
  obtain ⟨v,hv⟩ := derivative_surjective hr.pos hr.low hr.high h.low h.high hI
    (datum α (hg.cont hr.low) hK he')
  refine ⟨lift v,lift_c2 hr.pos _,Regular.of_hess (m:=0) hr.high.le (lift_c2 hr.pos _)
    (D2_holds hr.pos v),lift_even v,lift_robin hr.pos v,?_⟩
  intro x hx
  have hh := (derivative_apply hr.pos h.high.le hI.left.pos v ⟨x,hx⟩).symm
  rw [hv] at hh
  change variation k ((0,W),U) v x = g x at hh
  simp only [variation,neg_zero,Real.rpow_zero,one_mul,zero_mul,sub_zero,mixedVariation,
    disk_Hess_eq hr.pos hu.cap.reg h.cap.reg hU hx,
    disk_Hess_eq hr.pos hw.cap.reg (model_cap n R).reg hW hx,Hess_model] at hh
  rw [linearOp,sigmaOperator_apply h.high.le,hh]
  exact mul_div_cancel₀ _ (sigmaFactor_pos h.high.le _).ne'

theorem hom_second (h : Background R k u) (hr : RangeCondition R α) :
    HomogeneousIso R α 0 (sigmaOperator k u) := ⟨h.kernel hr.pos,h.solve hr⟩

end Background


end CapillaryLp.DiskSpace

