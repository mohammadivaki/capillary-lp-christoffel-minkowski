import CapillaryLp.LocalArea

/-! # Joint distribution of distance and direction in the complement -/
noncomputable section

open Set Metric Filter Topology MeasureTheory Module
open scoped ENNReal NNReal RealInnerProductSpace Pointwise

namespace CapillaryLp.Steiner

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {K P : ConvexBody V} {x y u v : V} {r s : ℝ} {d j k l : ℕ} {F W : Set V}

variable [MeasurableSpace V] [BorelSpace V]


open MeasurableSpace

def radius (v : V) : Ray :=
  ⟨if 0 < ‖v‖ then ‖v‖ else 1,mem_Ioi.mpr (by split <;> first | assumption | exact one_pos)⟩

omit [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
theorem radius_val (hv : 0 < ‖v‖) : (radius v : ℝ) = ‖v‖ := by
  simp only [radius,ite_eq_left hv]

omit [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] in
theorem radius_meas : Measurable (radius : V → Ray) := by
  unfold radius
  exact (Measurable.ite (measurableSet_lt measurable_const measurable_norm)
    measurable_norm measurable_const).subtype_mk

def radialPair (K : ConvexBody V) (x : V) := (unit (gap K x),radius (gap K x))

theorem radialPair_meas (K : ConvexBody V) : Measurable (radialPair K) :=
  (unit_meas.comp (gap_cont K).measurable).prodMk (radius_meas.comp (gap_cont K).measurable)

def distribution (K : ConvexBody V) :=
  (volume.restrict (K : Set V)ᶜ).map (radialPair K)

theorem distribution_apply (K : ConvexBody V) (hW : MeasurableSet W) (t : Ray) :
    distribution K (W ×ˢ Iio t) = tube K t W := by
  rw [distribution,Measure.map_apply (radialPair_meas K) (hW.prod measurableSet_Iio),
    Measure.restrict_apply ((radialPair_meas K) (hW.prod measurableSet_Iio)),tube_apply K _ hW]
  congr 1
  ext x
  constructor
  · rintro ⟨⟨hw,ht⟩,hx⟩
    have hh := gap_pos.mpr hx
    change (radius (gap K x) : ℝ) < t.val at ht
    rw [radius_val hh] at ht
    exact ⟨hh,ht,hw⟩
  rintro ⟨hh,ht,hw⟩
  refine ⟨⟨hw,?_⟩,gap_pos.mp hh⟩
  change (radius (gap K x) : ℝ) < t.val
  rw [radius_val hh]
  exact ht

def cylinders (V : Type) [MeasurableSpace V] : Set (Set (V × Ray)) :=
  image2 (· ×ˢ ·) {s | MeasurableSet s} (range Iio)

def spanning (K : ConvexBody V) : (distribution K).FiniteSpanningSetsIn (cylinders V) where
  set k := univ ×ˢ Iio (⟨k+1,mem_Ioi.mpr k.cast_add_one_pos⟩ : Ray)
  set_mem k := ⟨univ,MeasurableSet.univ,_,mem_range_self _,rfl⟩
  finite k := by rw [distribution_apply _ .univ]; exact measure_lt_top _ _
  spanning := iUnion_eq_univ_iff.mpr fun x =>
    ⟨⌊x.2.val⌋₊,mem_univ _,Nat.lt_floor_add_one x.2.val⟩

theorem distribution_eq (K : ConvexBody V) :
    distribution K = ∑ l ∈ Finset.range (finrank ℝ V),
      (term K l).prod (Measure.volumeIoiPow l) := by
  have hc := (0 : Measure V).toFiniteSpanningSetsIn
  have hd := Measure.finiteSpanningSetsIn_volumeIoiPow_range_Iio 0
  refine (spanning K).ext
    (generateFrom_eq_prod generateFrom_measurableSet
      ((borel_eq_generateFrom_Iio Ray).symm.trans BorelSpace.measurable_eq.symm)
      hc.isCountablySpanning hd.isCountablySpanning).symm
    (isPiSystem_measurableSet.prod isPiSystem_Iio) ?_
  rintro _ ⟨S,hs,_,⟨t,rfl⟩,rfl⟩
  rw [distribution_apply K hs,(expansion K).apply t.property,sum_apply]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [Measure.prod_prod,Measure.volumeIoiPow_apply_Iio,mul_comm]
  rfl

end CapillaryLp.Steiner
