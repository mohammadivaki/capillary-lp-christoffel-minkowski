import CapillaryLp.StereoRobinSpace

/-! # The stereographic representation of the even Robin solutions -/

noncomputable section

open Set Metric Filter Topology TauCeti
open scoped NNReal RealInnerProductSpace ContDiff

namespace CapillaryLp.DiskSpace.LLN

open Wide HolderModel

variable {n : ℕ} {θ : ℝ} {α : ℝ≥0}

set_option maxHeartbeats 600000 in
theorem stereoSolution (N : HolderModel n (radius θ) α 2 ℝ) (hθ : Acute θ)
    (hr : RangeCondition (Real.tan θ) α) :
    ∃ I : Solution n (Real.tan θ) α ≃L[ℝ] ↥(obliqueSpace N),
      ∀ u, EqOn (N.function (I u).val)
        (support (lift u) ∘ inverseChangeChart) (disk n (radius θ)) := by
  let R := Real.tan θ
  let M := HolderModel.build n R α 2 ℝ
  let A := stereoPull M N hθ hr.low hr.high.le
  let P (x : disk n R) : Solution n R α →L[ℝ] ℝ := (w x.val)⁻¹ • evalVal x.val
  let Q (x : disk n R) := M.atPoint x ∘L A.symm.toContinuousLinearMap ∘L (obliqueSpace N).subtypeL
  have ht (u : Solution n R α) (v : ↥(obliqueSpace N)) :
      (∀ x, P x u = Q x v) ↔ EqOn (M.function (A.symm v.val)) (support (lift u)) (disk n R) := by
    have he (x : disk n R) : P x u = support (lift u) x := by
      change (w x.val)⁻¹ * evalVal x.val u = _
      rw [evalVal_eq hr.pos x.property,support,div_eq_inv_mul]
    have he' (x : disk n R) : Q x v = M.function (A.symm v.val) x := M.atPoint_apply x _
    simp only [he,he']
    exact ⟨fun h x hx => (h ⟨x,hx⟩).symm,fun h x => (h x.2).symm⟩
  have hw : Regular R α 2 (w (n:=n)) :=
    regular_smooth hr.high.le (fun _ _ => w_smooth.contDiffAt) _
  suffices hh : ∃ I : Solution n R α ≃L[ℝ] ↥(obliqueSpace N),
      ∀ u x, P x u = Q x (I u) by
    obtain ⟨I,hI⟩ := hh
    refine ⟨I,fun u z hz => ?_⟩
    have he := stereoPull_apply M N hθ hr.low hr.high.le (A.symm (I u).val) hz
    change N.function (A (A.symm (I u).val)) z = _ at he
    rw [ContinuousLinearEquiv.apply_symm_apply] at he
    exact he.trans (((ht _ _).mp (hI u)) (inverseChangeChart_region hθ hz))
  apply relation_iso
  · intro u
    have hu := lift_c2 hr.pos u
    have hr' := Regular.of_hess (m:=0) hr.high.le hu (D2_holds hr.pos u)
    obtain ⟨v,hv⟩ := M.of_even hr.low (hr'.div hw hr.low (fun _ _ => (w_pos _).ne'))
      (fun x hx => by rw [lift_even u x hx,w_neg])
    have hb : A v ∈ obliqueSpace N := by
      apply (oblique_iff M N hθ hr v (fun _ hx => support_cd2 (hu _ hx))
        (s:=support (lift u)) hv).mpr
      rw [lift_support]
      exact lift_robin hr.pos u
    refine ⟨⟨A v,hb⟩,(ht _ _).mpr ?_,fun z hz => Subtype.ext (A.symm.injective ?_)⟩
    · simpa only [ContinuousLinearEquiv.symm_apply_apply] using! hv
    rw [ContinuousLinearEquiv.symm_apply_apply]
    exact M.ext_even hr.pos (((ht _ _).mp hz).trans hv.symm)
  intro v
  obtain ⟨s,hs,hg,he,hv⟩ := M.representative hr (by decide) (A.symm v.val)
  have hc : C2 R (CapillaryLp.lift s) := fun x hx => (w_cd2 x).mul (hs _ hx)
  have hb : Robin R (CapillaryLp.lift s) := by
    apply (oblique_iff M N hθ hr _ hs hv).mp
    change A (A.symm v.val) ∈ obliqueSpace N
    rw [ContinuousLinearEquiv.apply_symm_apply]
    exact v.property
  have hp : EvenOn R (CapillaryLp.lift s) := fun x hx => by
    simp only [CapillaryLp.lift,w_neg,he _ hx]
  obtain ⟨_,hk⟩ := ((hw.mul hg hr.low).hess (m:=0) hr.pos hc).holds
  obtain ⟨u,hu⟩ := bundle hr.high.le hc hb hp hk
  have he' : EqOn (M.function (A.symm v.val)) (support (lift u)) (disk n R) := by
    intro x hx
    rw [hv hx,support,hu hx,CapillaryLp.lift,mul_div_cancel_left₀ _ (w_pos x).ne']
  refine ⟨u,(ht _ _).mpr he',fun y hy => solution_ext hr.pos ?_⟩
  intro x hx
  exact (div_left_inj₀ (w_pos x).ne').mp ((((ht _ _).mp hy) hx).symm.trans (he' hx))

end CapillaryLp.DiskSpace.LLN
