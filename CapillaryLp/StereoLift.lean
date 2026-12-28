import CapillaryLp.StereoRobinSpace
import CapillaryLp.BoundaryLift

/-! # Even extensions for the stereographic Robin operator in Lemma 6.1 -/

noncomputable section

open Set Metric Filter Topology TauCeti
open scoped NNReal RealInnerProductSpace ContDiff

namespace CapillaryLp.DiskSpace.LLN

open Wide HolderModel

variable {n : ℕ} {R θ : ℝ} {α : ℝ≥0}

/-- Prescribe the radial derivative on the boundary and set the trace equal to zero. -/
theorem extend_normal_zero (hr : RangeCondition R α)
    {u : E n → ℝ} (hu : Regular R α 1 u) (he : EvenOn R u) :
    ∃ v, C2 R v ∧ Regular R α 2 v ∧ EvenOn R v ∧
      ∀ x, ‖x‖ = R → v x = 0 ∧ fderiv ℝ v x x = u x := by
  obtain ⟨η,hη⟩ := cutoff_exists n hr.pos
  obtain ⟨g,hg,hgu,hgr⟩ := hu.extension hr.pos hr.low
  have hc : ContDiff ℝ 1 g := hg.of_le (by norm_cast)
  let f := normalLift R η g
  have hf : Differentiable ℝ f := fun x => ((depth_cd n R).differentiable (by simp) x).mul
    (hη.mean_diff hc x)
  have ht := evenPart_reg hr (hη.regular (m:=0) hr hgr hg)
  obtain ⟨v,hv,hvf,hvr⟩ := ht.extension hr.pos hr.low
  have h2 : C2 R v := fun _ _ => (hv.of_le (by norm_num)).contDiffAt
  refine ⟨v,h2,hvr,?_,?_⟩
  · intro x hx
    rw [hvf (show -x ∈ disk n R by simpa using hx),hvf hx]
    simp [evenPart,add_comm]
  intro x hx
  have hm := mem_disk.mpr hx.le
  have hn : ‖-x‖ = R := by simpa using hx
  have hz : v x = 0 := by
    rw [hvf hm]
    simp [evenPart,normalLift,depth_zero hr.pos hx,depth_zero hr.pos hn]
  refine ⟨hz,?_⟩
  have ha : Differentiable ℝ (evenPart f) :=
    differentiable_const _ |>.mul (hf.add (hf.comp differentiable_id.neg))
  rw [← sub_zero (fderiv ℝ v x x),← hz,disk_deriv_eq hr.pos hm (h2.diff hm) (ha x) hvf,
    hvf hm,evenPart_deriv hf,hη.lift_robin hr.pos hc hx,hη.lift_robin hr.pos hc hn,
    hgu hm,hgu (mem_disk.mpr hn.le),he _ hm]
  ring

/-- On the boundary the inward oblique field is parallel to the inward normal. -/
theorem stereoOblique_outward (hθ : Acute θ) (z : Rim n (radius θ)) :
    stereoOblique θ z.val = (1 / (1 + Real.cos θ)) • outward (radius θ) z.val := by
  have hr := radius_pos (of_acute hθ)
  rw [← inward_oblique hθ z,inner_neg_neg,stereoOblique,outward,real_inner_smul_left,
    real_inner_smul_right,real_inner_self_eq_norm_sq,z.property,smul_smul]
  congr 1
  field_simp

/-- The nonzero normal component of the oblique field permits arbitrary even Robin data. -/
theorem inwardRobin_surjective (V : HolderModel n (radius θ) α 2 ℝ)
    (W : HolderModel n (radius θ) α 1 ℝ) (hθ : Acute θ) (ha : 0 < α) (ha' : α < 1)
    (g : W.Boundary) :
    ∃ v : V.Even, ∀ z : Rim n (radius θ), -inwardRobin V z v = W.boundaryAt z g := by
  have hr := radius_pos (of_acute hθ)
  have hc := hθ.cos_pos
  obtain ⟨u,hu,he,hg⟩ := W.boundary_rep ((radius θ * (1 + Real.cos θ)) • g)
  obtain ⟨v,hv,hv',he',hb⟩ := extend_normal_zero ⟨hr,ha,ha'⟩ hu he
  obtain ⟨s,hs⟩ := V.of_even ha hv' he'
  refine ⟨s,fun z => ?_⟩
  have hz := mem_disk.mpr z.property.le
  obtain ⟨h₀,h₁⟩ := hb z z.property
  rw [inwardRobin_apply,V.grad_eq hr (by decide) hs hv hz,hs hz,h₀,mul_zero,add_zero,
    neg_neg,stereoOblique_outward hθ z,outward,map_smul,map_smul,h₁,← hg z,map_smul]
  simp only [smul_eq_mul]
  field_simp

end CapillaryLp.DiskSpace.LLN
