import CapillaryLp.SigmaOperator
import CapillaryLp.HomogeneousIso
import CapillaryLp.LinearIso
import CapillaryLp.LLNCompactValue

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

/-- Shift the interior linearization by a positive multiple of σₖ/u
on the even subspace with homogeneous Robin data. -/
theorem initial_fredholm (h : Background R k u) (hr : RangeCondition R α)
    [CompleteSpace X] [CompleteSpace Y]
    (I : Solution n R α ≃L[ℝ] X) (J : Target n R α ≃L[ℝ] Y)
    {U W : Solution n R α} (hu : Strict U) (hw : Strict W)
    (hU : EqOn (lift U) u (disk n R)) (hW : EqOn (lift W) (model R) (disk n R)) :
    (derivative k ((0,W),U)).IsInvertible := by
  let d : ℝ := k/2
  have hk : (0:ℝ) < k := by exact_mod_cast (show 0 < k from h.low)
  have hi : RegularInput k ((d,W),U) := ⟨hu,hw,by change 0 ≤ d; unfold d; positivity,
    by change d < k; exact half_lt_self hk⟩
  have hh : Smooth R (fun x => u x ^ d) :=
    fun x hx => (h.smooth x hx).rpow_const_of_ne (h.pos x hx).ne'
  obtain ⟨A,hA⟩ := (HolderModel.build n R α 0 ℝ).multiply hr hh
    (fun x hx => Real.rpow_pos_of_pos (h.pos x hx) _) (fun x hx => by rw [h.even x hx])
  let B : Solution n R α →L[ℝ] Target n R α :=
    A.toContinuousLinearMap ∘L derivative k ((d,W),U)
  have hb : B.IsInvertible := ContinuousLinearMap.isInvertible_iff_bijective.mpr
    (A.bijective.comp (derivative_bijective hr.pos hr.low hr.high h.low h.high hi))
  have hi₀ : RegularInput k ((0,W),U) := ⟨hu,hw,le_rfl,hk⟩
  let D := derivative k ((0,W),U)
  let C (L : Solution n R α →L[ℝ] Target n R α) :=
    J.toContinuousLinearMap ∘L L ∘L I.symm.toContinuousLinearMap
  have hb' : (C B).IsInvertible := ContinuousLinearMap.isInvertible_iff_bijective.mpr
    (J.bijective.comp ((ContinuousLinearMap.isInvertible_iff_bijective.mp hb).comp I.symm.bijective))
  have hi' : Function.Injective (C D) :=
    J.injective.comp ((hi₀.inj hr.pos h.low h.high).comp I.symm.injective)
  suffices hc : IsCompactOperator (B - D) by
    have hc' : IsCompactOperator (C B - C D) := by
      have he : C B - C D = C (B - D) := by
        ext v
        simp [C]
      rw [he]
      exact (hc.comp_clm I.symm.toContinuousLinearMap).clm_comp J.toContinuousLinearMap
    have hh := CapillaryLp.LLN.compact_perturbation hb' hc' hi'
    have hbj := J.symm.bijective.comp
      ((ContinuousLinearMap.isInvertible_iff_bijective.mp hh).comp I.bijective)
    refine ContinuousLinearMap.isInvertible_iff_bijective.mpr ?_
    have he : J.symm ∘ (C D) ∘ I = ⇑D := by ext; simp [C]
    rwa [he] at hbj
  unfold D
  let f (x : E n) := -d * (md k (Hess u x) (Hess w x) / u x)
  have hf : Smooth R f := by
    have hs : Smooth R (w (n:=n)) := fun _ _ => w_smooth.contDiffAt
    exact fun x hx => contDiffAt_const.mul ((md_cd (h.smooth.hessian _ hx)
      (hs.hessian _ hx) k).div (h.smooth _ hx) (h.pos x hx).ne')
  apply compact_zeroth hr _ hf
  intro v x hx
  have ha : raw (B v).val x = u x ^ d * raw (derivative k ((d,W),U) v).val x := hA _ hx
  change raw ((B v).val - (derivative k ((0,W),U) v).val) x = _
  rw [raw_apply _ hx,HolderSpace.sub_apply,← raw_apply _ hx,ha,
    derivative_raw hr.pos h.high.le hi.left.pos _ hx,derivative_apply hr.pos h.high.le hi₀.left.pos]
  simp only [variation,neg_zero,Real.rpow_zero,one_mul,zero_mul,sub_zero,mixedHess,
    hU hx,disk_Hess_eq hr.pos hu.cap.reg h.cap.reg hU hx,
    disk_Hess_eq hr.pos hw.cap.reg (model_cap n R).reg hW hx,Hess_model]
  rw [← mul_assoc,← Real.rpow_add (h.pos _ hx),add_neg_cancel,Real.rpow_zero]
  unfold f
  ring


theorem solve_in_chart (h : Background R k u) (hr : RangeCondition R α)
    [CompleteSpace X] [CompleteSpace Y]
    (I : Solution n R α ≃L[ℝ] X) (J : Target n R α ≃L[ℝ] Y)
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
  have hi := h.initial_fredholm hr I J hu hw hU hW
  obtain ⟨v,hv⟩ := (ContinuousLinearMap.isInvertible_iff_bijective.mp hi).2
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

theorem hom_second_in_chart (h : Background R k u) (hr : RangeCondition R α)
    [CompleteSpace X] [CompleteSpace Y]
    (I : Solution n R α ≃L[ℝ] X) (J : Target n R α ≃L[ℝ] Y) :
    HomogeneousIso R α 0 (sigmaOperator k u) := ⟨h.kernel hr.pos,h.solve_in_chart hr I J⟩

theorem hom_second (h : Background R k u) (hr : RangeCondition R α) :
    HomogeneousIso R α 0 (sigmaOperator k u) :=
  h.hom_second_in_chart hr (ContinuousLinearEquiv.refl ℝ _) (ContinuousLinearEquiv.refl ℝ _)

end Background


end CapillaryLp.DiskSpace

