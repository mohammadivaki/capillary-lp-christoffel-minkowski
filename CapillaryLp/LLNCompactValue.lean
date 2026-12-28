import CapillaryLp.LLNFredholm
import CapillaryLp.HolderEquiv
import CapillaryLp.JetBound

/-! # Compactness of the zeroth order term in Lemma 6.1 -/
noncomputable section

open Set Metric Filter Topology TauCeti
open scoped NNReal ContDiff

namespace CapillaryLp.DiskSpace

variable {ι : Type} {n : ℕ} {R : ℝ} {α : ℝ≥0}
    {X Y Z : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z]

namespace LLN

theorem dominated_compact [CompleteSpace Y] {D : X →L[ℝ] Y} {B : X →L[ℝ] Z}
    (hi : Function.Injective B) (hc : IsCompact (closure (B '' closedBall 0 1)))
    (hb : ∃ C : ℝ, ∀ x : {x : X // ‖B x‖ ≤ 1}, ‖D x.val‖ ≤ C) :
    IsCompactOperator D := by
  obtain ⟨C,hC⟩ := hb
  have hh (x : X) : ‖D x‖ ≤ (C.toNNReal:ℝ) * ‖B x‖ := by
    by_cases h : B x = 0
    · simp [hi (h.trans (map_zero B).symm)]
    have hz : ‖B (‖B x‖⁻¹ • x)‖ ≤ 1 := by
      rw [map_smul,norm_smul,norm_inv,Real.norm_of_nonneg (norm_nonneg _),
        inv_mul_cancel₀ (norm_ne_zero_iff.mpr h)]
    have he : ‖D (‖B x‖⁻¹ • x)‖ ≤ (C.toNNReal:ℝ) := (hC ⟨_,hz⟩).trans (Real.le_coe_toNNReal _)
    rwa [map_smul,norm_smul,norm_inv,Real.norm_of_nonneg (norm_nonneg _),inv_mul_le_iff₀
      (norm_pos_iff.mpr h),mul_comm] at he
  let f (z : range B) := D z.property.choose
  have he (z : range B) : B z.property.choose = z.val := z.property.choose_spec
  have hl : LipschitzWith C.toNNReal f := by
    refine LipschitzWith.of_dist_le_mul fun x y => ?_
    have h := hh (x.property.choose - y.property.choose)
    rwa [map_sub,map_sub,he x,he y,← dist_eq_norm,← dist_eq_norm] at h
  let S := (Subtype.val : range B → Z) ⁻¹' (B '' closedBall 0 1)
  have ht : TotallyBounded S := by
    apply (totallyBounded_image_iff (isUniformInducing_val (range B))).mp
    exact hc.totallyBounded.subset (image_preimage_subset _ _ |>.trans subset_closure)
  apply (isCompactOperator_iff_exists_mem_nhds_isCompact_closure_image _).mpr
  refine ⟨_,closedBall_mem_nhds _ zero_lt_one,isCompact_iff_totallyBounded_isComplete.mpr
    ⟨?_ ,isClosed_closure.isComplete⟩⟩
  apply TotallyBounded.closure
  apply (ht.image hl.uniformContinuous).subset
  rintro _ ⟨x,hx,rfl⟩
  let z : range B := ⟨B x,x,rfl⟩
  exact ⟨z,⟨x,hx,rfl⟩,congrArg D (hi (he z))⟩

theorem holder_norm_bound {v : ι → H n R α X}
    (hu : Uniform α (fun i => raw (v i)) (disk n R)) :
    ∃ B : ℝ, ∀ i, ‖v i‖ ≤ B := by
  obtain ⟨K,M,h⟩ := hu
  refine ⟨M + (K:ℝ),fun i => ?_⟩
  refine HolderSpace.norm_le_of_norm_le_of_holderWith M.coe_nonneg ?_ ?_
  · intro p
    rw [← raw_coe]
    exact (h i).2 p p.property
  · intro p q
    rw [← raw_coe (v i) p,← raw_coe (v i) q]
    exact (h i).1 p p.property q q.property

end LLN

/-- On the even Robin space multiplication by a fixed smooth coefficient
is compact from order two to order zero at the same Hölder exponent. -/
theorem compact_zeroth (hr : RangeCondition R α)
    (D : Solution n R α →L[ℝ] Target n R α) {f : E n → ℝ} (hf : Smooth R f)
    (he : ∀ v, EqOn (raw (D v).val) (fun x => f x * lift v x) (disk n R)) :
    IsCompactOperator D := by
  apply LLN.dominated_compact (DiskSpace.inclusion_injective hr.low.le)
    ((inclusion_compact hr.low).isCompact_closure_image_closedBall 1)
  let I := {v : Solution n R α // ‖DiskSpace.inclusion hr.low.le v‖ ≤ 1}
  have hb (v : I) := jet_bound (M:=1) hr.pos hr.low.le v.2
  have hv : Uniform α (fun v : I => lift v.val) (disk n R) :=
    ⟨_,1,fun v => ⟨(hb v).val_holder (lift_c2 hr.pos _) hr.high.le,(hb v).val⟩⟩
  have hf' := (regular_smooth hr.high.le hf 0).holds.uniform (ι:=I) hr.low (disk_compact _ _)
  have hc : Uniform α (fun i : I => raw (D i.val).val) (disk n R) :=
    (hf'.mul hv).congr (fun i => (he i.val).symm)
  exact LLN.holder_norm_bound (v:=fun i : I => (D i.val).val) hc

end CapillaryLp.DiskSpace
