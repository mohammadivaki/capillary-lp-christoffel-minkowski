import CapillaryLp.LocalSteiner
import PaperLib.Geometry.Convex.MixedVolume.Properties

/-! # Positivity of the area measures of a convex body with nonempty interior -/
noncomputable section

open Set Metric Filter Topology MeasureTheory Module
open scoped ENNReal NNReal RealInnerProductSpace Pointwise

namespace CapillaryLp.Steiner

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {K : ConvexBody V} {r : ℝ} {d j k : ℕ}

private theorem positive_coefficients (hd : 0 < d)
    {P : ConvexBody (EuclideanSpace ℝ (Fin d))}
    (hp : (interior (P : Set (EuclideanSpace ℝ (Fin d)))).Nonempty) :
    ∃ c : ℕ → ℝ, (∀ j ≤ d, 0 < c j) ∧ ∀ r : ℝ, 0 < r →
      volume.real ((P : Set (EuclideanSpace ℝ (Fin d))) + closedBall 0 r) =
        ∑ j ∈ Finset.range (d+1), c j * r^j := by
  let B := ConvexBody.closedUnitBall (EuclideanSpace ℝ (Fin d))
  let A : Fin 2 → ConvexBody (EuclideanSpace ℝ (Fin d)) := fun i => if i = 0 then B else P
  let m := fun f : Fin d → Fin 2 => (Finset.univ.filter fun i => f i = 0).card
  let v := fun f : Fin d → Fin 2 => ConvexBody.mixedVolume (A ∘ f)
  refine ⟨fun j => ∑ f with m f = j, v f,?_,?_⟩
  · intro j hj
    apply Finset.sum_pos
    · intro f _
      apply ConvexBody.mixedVolume_pos_of_nonempty_interior
      intro i
      simp only [Function.comp_apply,A]
      split
      · exact ConvexBody.interior_closedUnitBall_nonempty
      exact hp
    refine ⟨fun i => if i.val < j then 0 else 1,Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩⟩
    simpa [m] using card_initial hj
  intro r hr
  let t : Fin 2 → ℝ := fun i => if i = 0 then r else 1
  have he := ConvexBody.volume_sum_smul_eq_sum_mixedVolume hd A t (fun i => by
    unfold t; split <;> positivity)
  have he' : (∑ i, t i • A i) = P + r • B := by
    simp [Fin.sum_univ_two,A,t,add_comm]
  rw [he',ConvexBody.coe_add,ConvexBody.coe_smul,ConvexBody.coe_closedUnitBall,
    smul_unitClosedBall,Real.norm_of_nonneg hr.le] at he
  rw [he,← Finset.sum_fiberwise_of_maps_to (g:=m) (t:=Finset.range (d+1)) (by
    intro f _
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le ((Finset.card_filter_le _ _).trans
      (by simp))))]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun f hf => ?_
  change v f * (∏ i, if f i = 0 then r else 1) = v f * r^j
  rw [← Finset.prod_filter (fun i => f i = 0) (fun _ => r),Finset.prod_const,
    show (Finset.univ.filter fun i => f i = 0).card = j from (Finset.mem_filter.mp hf).2]

variable [MeasurableSpace V] [BorelSpace V]

private theorem parallel_polynomial (K : ConvexBody V) (hr : 0 < r) :
    volume.real ((K : Set V) + closedBall 0 r) =
      ∑ j ∈ Finset.range (finrank ℝ V+1),
        (if j = 0 then volume.real (K : Set V) else
          (term K (j-1)).real univ / (j:ℝ)) * r^j := by
  have hs : (K : Set V) + closedBall 0 r = parallelSet K r univ ∪ (K : Set V) := by
    ext x
    constructor
    · rintro ⟨y,hy,z,hz,rfl⟩
      by_cases hx : y+z ∈ K
      · exact Or.inr hx
      exact Or.inl ⟨gap_pos.mpr hx,(gap_le hy _).trans
        (by rw [add_sub_cancel_left]; exact mem_closedBall_zero_iff.mp hz),mem_univ _⟩
    rintro (hx|hx)
    · exact ⟨_,foot_mem K x,gap K x,mem_closedBall_zero_iff.mpr hx.2.1,add_sub_cancel _ _⟩
    exact ⟨_,hx,0,mem_closedBall_self hr.le,add_zero _⟩
  have hd : Disjoint (parallelSet K r univ) (K : Set V) :=
    disjoint_left.mpr fun _ h h' => gap_pos.mp h.1 h'
  have hf : volume (parallelSet K r univ) ≠ ∞ := by
    rw [parallel_volume _ hr .univ]
    exact measure_ne_top _ _
  rw [hs,measureReal_union hd K.isClosed.measurableSet hf K.isCompact.measure_lt_top.ne,
    measureReal_def,parallel_volume _ hr .univ,← measureReal_def,tube_real _ hr,
    Finset.sum_range_succ']
  simp only [ite_true,pow_zero,mul_one,Nat.succ_ne_zero,ite_false,Nat.add_sub_cancel,
    Nat.cast_add,Nat.cast_one]
  congr 1
  exact Finset.sum_congr rfl fun j _ => by ring

theorem area_pos_of_interior (hi : (interior (K : Set V)).Nonempty) (hk : k < finrank ℝ V) :
    0 < areaMeasure K k (sphere 0 1) := by
  let T := (stdOrthonormalBasis ℝ V).repr
  let P := K.map T.toLinearIsometry.toContinuousLinearMap
  have hi' : (interior (P : Set (EuclideanSpace ℝ (Fin (finrank ℝ V))))).Nonempty :=
    (hi.image T).mono (interior_maximal (image_mono interior_subset)
      (T.toHomeomorph.isOpenMap _ isOpen_interior))
  obtain ⟨c,hc,he⟩ := positive_coefficients (Nat.zero_lt_of_lt hk) hi'
  have he' (r : ℝ) (hr : 0 < r) : volume.real ((K : Set V) + closedBall 0 r) =
      ∑ j ∈ Finset.range (finrank ℝ V+1), c j * r^j := by
    rw [← he r hr]
    have hs : (P : Set (EuclideanSpace ℝ (Fin (finrank ℝ V)))) + closedBall 0 r =
        T '' ((K : Set V) + closedBall 0 r) := by
      rw [Set.image_add T,T.image_closedBall,map_zero]
      rfl
    have hme : MeasurableSet (T '' ((K : Set V) + closedBall 0 r)) :=
      ((K.isCompact.add (isCompact_closedBall _ _)).image T.continuous).measurableSet
    rw [hs,measureReal_def,measureReal_def,← T.measurePreserving.measure_preimage hme.nullMeasurableSet,
      preimage_image_eq _ T.injective]
  have hm := Nat.sub_le (finrank ℝ V) k
  have hn := coeff_unique (fun r hr => (parallel_polynomial K hr).symm.trans (he' r hr)) hm
  have hp := hc _ hm
  rw [← hn,ite_eq_right (Nat.sub_pos_of_lt hk).ne',
    show finrank ℝ V-k-1 = finrank ℝ V-1-k by omega] at hp
  by_contra! hz
  have hz' : areaMeasure K k = 0 := by
    apply Measure.measure_univ_eq_zero.mp
    rw [← measure_add_measure_compl isClosed_sphere.measurableSet,nonpos_iff_eq_zero.mp hz,
      area_concentrated,zero_add]
  rw [term_eq K (k:=k) (by omega),hz',smul_zero] at hp
  simp at hp

end CapillaryLp.Steiner
