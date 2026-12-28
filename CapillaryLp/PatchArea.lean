import CapillaryLp.PatchVolume
import CapillaryLp.Spectrum
import CapillaryLp.SphericalMeasure

/-! # The classical area measures and spherical volume in the chart -/
noncomputable section

open Set Metric Filter Topology
open scoped RealInnerProductSpace ContDiff

namespace CapillaryLp

variable {n : ℕ} {R : ℝ} {u v : E n → ℝ} {x y : E n}

open MeasureTheory Steiner
open scoped ENNReal

variable {K : Solid (n+1)} {z p : Space n} {S : Set (E n)} {k j : ℕ} {r : ℝ}

theorem Patch.area_real (h : Patch K R u) (hu : Cap R u) (hk : k ≤ n)
    (hs : S ⊆ disk n R) (hm : MeasurableSet S) :
    (areaMeasure K k).real (direction '' S) = ∫ x in S, w x * area k u x := by
  have he := h.coefficient hu.reg (fun _ hx => (hu.Hess_posDef hx).posSemidef) hs hm
    (Nat.sub_le n k)
  rw [term_eq (k:=k) K (by rw [finrank_euclideanSpace_fin]; omega),
    finrank_euclideanSpace_fin,Nat.add_sub_cancel,measureReal_def,smul_apply,
    smul_eq_mul,ENNReal.toReal_mul,ENNReal.toReal_natCast,Nat.choose_symm hk] at he
  refine (mul_left_cancel₀ (show (n.choose k : ℝ) ≠ 0 from
    Nat.cast_ne_zero.mpr (Nat.choose_pos hk).ne') he).trans ?_
  exact setIntegral_congr_fun hm fun x _ => by rw [area,mixedHess,mixedHess,md_rev _ _ hk]

theorem classical_chart (hn : 0 < n) (hR : 0 < R) (hu : Cap R u) (hk : k ≤ n)
    (hs : S ⊆ disk n R) (hm : MeasurableSet S) :
    (areaMeasure (solid R u) k).real (direction '' S) = ∫ x in S, w x * area k u x :=
  (solid_patch hn hR hu).area_real hu hk hs hm

theorem origin_gap (q : E (n+1)) : gap 0 q = q := by
  have he : foot 0 q = 0 := foot_mem 0 q
  rw [gap,he,sub_zero]

theorem angular_chart (hs : S ⊆ disk n R) (hm : MeasurableSet S) :
    (angular (E (n+1))).real (direction '' S) = ∫ x in S, w x * (Hess w x).det := by
  have hc : C2 R (0 : E n → ℝ) := fun _ _ => contDiffAt_const
  have hz (x : E n) : Hess 0 x = 0 := by ext; simp [Hess]
  have ht := (origin_patch n R).tube_integral hc
    (fun x _ => by rw [hz]; exact Matrix.PosSemidef.zero) hs hm 1
  have he : gap (0 : Solid (n+1)) = id := funext origin_gap
  have hW := (direction_meas n).measurableSet_image' hm
  rw [measureReal_def,tube_apply _ _ hW,he,Set.preimage_id,sector_volume one_pos hW,
    finrank_euclideanSpace_fin,Nat.add_sub_cancel,ENNReal.toReal_mul,coeff_real zero_le_one,
    one_pow] at ht
  simp only [hz,zero_add,Matrix.det_smul,Fintype.card_fin,integral_const_mul,
    integral_mul_const,integral_Ioc_pow zero_le_one,one_pow] at ht
  apply mul_left_cancel₀ (show (1:ℝ) / (n+1:ℝ) ≠ 0 by positivity)
  refine ht.trans ?_
  rw [← integral_const_mul]
  exact setIntegral_congr_fun hm fun _ _ => by ring

theorem hausdorff_chart (hs : S ⊆ disk n R) (hm : MeasurableSet S) :
    (μHE[n] : Measure (E (n+1))).real (direction '' S) = ∫ x in S, w x * (Hess w x).det := by
  rw [← angular_chart hs hm,angular_hausdorff,finrank_euclideanSpace_fin,Nat.add_sub_cancel,
    measureReal_def,measureReal_def,Measure.restrict_apply
      ((direction_meas n).measurableSet_image' hm),inter_eq_self_of_subset_left]
  rintro _ ⟨x,_,rfl⟩
  exact mem_sphere_zero_iff_norm.mpr (direction_unit x)

end CapillaryLp

