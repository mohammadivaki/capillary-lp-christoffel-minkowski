import CapillaryLp.AreaContinuity
import CapillaryLp.BeltSupport
import Mathlib.MeasureTheory.Measure.Portmanteau

/-! # Passage to the limit on closed and relatively open spherical sets -/
noncomputable section

open Set Metric Filter Topology MeasureTheory Module
open scoped ENNReal NNReal RealInnerProductSpace Pointwise

namespace CapillaryLp.Steiner

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {K P : ConvexBody V} {x y u v : V} {r s : ℝ} {d j k l : ℕ} {F W : Set V}

variable {L : Submodule ℝ V} {H : ConvexBody L} {ξ : L} {η : Lᗮ} {β : ℝ} {e m : ℕ}

open Real

variable {a b θ : ℝ} {U : Set L} {D : Set Lᗮ} {I : Set ℝ}

variable [MeasurableSpace V] [BorelSpace V] {A : ℕ → ConvexBody V} {z : Lᗮ} {δ : ℝ} {C : ℝ≥0∞}

theorem area_limit_closed (hA : Tendsto A atTop (𝓝 K)) (hW : IsClosed W)
    (he : ∀ᶠ i in atTop, C ≤ areaMeasure (A i) k W) :
    C ≤ areaMeasure K k W :=
  (le_limsup_of_frequently_le he.frequently).trans
    (FiniteMeasure.limsup_measure_closed_le_of_tendsto
      (((area_cont k).tendsto K).comp hA) hW)

theorem area_limit_open (hA : Tendsto A atTop (𝓝 K)) (hW : IsOpen W)
    (he : ∀ᶠ i in atTop, areaMeasure (A i) k W ≤ C) :
    areaMeasure K k W ≤ C := by
  have ht := ((area_cont k).tendsto K).comp hA
  have hu : Tendsto (fun i => areaMeasure (A i) k univ) atTop (𝓝 (areaMeasure K k univ)) := by
    have hh := FiniteMeasure.tendsto_iff_forall_lintegral_tendsto.mp ht 1
    simp at hh
    exact hh
  have hc : areaMeasure K k univ - C ≤ areaMeasure K k Wᶜ := by
    have hh := ENNReal.Tendsto.sub hu (tendsto_const_nhds (x:=C))
      (Or.inl (measure_ne_top _ _))
    rw [← hh.limsup_eq]
    refine le_trans (limsup_le_limsup ?_)
      (FiniteMeasure.limsup_measure_closed_le_of_tendsto ht hW.isClosed_compl)
    filter_upwards [he] with i hi
    change areaMeasure (A i) k univ - C ≤ areaMeasure (A i) k Wᶜ
    exact tsub_le_iff_right.mpr (by
      rw [add_comm,← measure_add_measure_compl hW.measurableSet]
      exact add_le_add_left hi _)
  apply (ENNReal.add_le_add_iff_right (measure_ne_top (areaMeasure K k) Wᶜ)).mp
  rw [measure_add_measure_compl hW.measurableSet,add_comm]
  exact tsub_le_iff_right.mp hc

omit [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
theorem openSphere_extension (hs : W ⊆ sphere 0 1) (ho : openSphere W) :
    ∃ G : Set V, IsOpen G ∧ G ∩ sphere 0 1 = W := by
  obtain ⟨G,hG,hg⟩ := isOpen_induced_iff.mp ho
  refine ⟨G,hG,Subset.antisymm ?_ ?_⟩
  · intro x hx
    exact show (⟨x,hx.2⟩ : sphere (0:V) 1) ∈ Subtype.val ⁻¹' W by rw [← hg]; exact hx.1
  · intro x hx
    refine ⟨?_,hs hx⟩
    exact show (⟨x,hs hx⟩ : sphere (0:V) 1) ∈ Subtype.val ⁻¹' G by rw [hg]; exact hx

omit [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] in
theorem openSphere_meas (hs : W ⊆ sphere 0 1) (ho : openSphere W) :
    MeasurableSet W := by
  obtain ⟨G,hG,rfl⟩ := openSphere_extension hs ho
  exact hG.measurableSet.inter isClosed_sphere.measurableSet

theorem openSphere_pos (hs : W ⊆ sphere 0 1) (ho : openSphere W) (hne : W.Nonempty) :
    0 < angular V W := by
  rw [angular_apply (openSphere_meas hs ho)]
  obtain ⟨x,hx⟩ := hne
  exact IsOpen.measure_pos _ ho ⟨⟨x,hs hx⟩,hx⟩

theorem area_limit_relative (hA : Tendsto A atTop (𝓝 K)) (hs : W ⊆ sphere 0 1)
    (ho : openSphere W) (he : ∀ᶠ i in atTop, areaMeasure (A i) k W ≤ C) :
    areaMeasure K k W ≤ C := by
  obtain ⟨G,hG,rfl⟩ := openSphere_extension hs ho
  refine (measure_mono inter_subset_left).trans (area_limit_open hA hG ?_)
  filter_upwards [he] with i hi
  refine (measure_congr ?_).le.trans hi
  filter_upwards [area_ae (A i) k] with u hu
  exact ⟨fun h => ⟨h,mem_sphere_zero_iff_norm.mpr hu⟩,fun h => h.1⟩

theorem area_liminf_open (hA : Tendsto A atTop (𝓝 K)) (hs : W ⊆ sphere 0 1)
    (ho : openSphere W) :
    areaMeasure K k W ≤ liminf (fun i => areaMeasure (A i) k W) atTop := by
  by_contra! h
  obtain ⟨c,hc,hc'⟩ := exists_between h
  obtain ⟨ψ,hψ,hp⟩ := subseq_forall_of_frequently
    (p:=fun K : ConvexBody V => areaMeasure K k W < c) hA
    (frequently_lt_of_liminf_lt (by isBoundedDefault) hc)
  exact hc'.not_ge (area_limit_relative hψ hs ho (Eventually.of_forall fun i => (hp i).le))

theorem area_limsup_closed (hA : Tendsto A atTop (𝓝 K)) (W : Set V) :
    limsup (fun i => areaMeasure (A i) k W) atTop ≤
      limsup (fun i => areaMeasure (A i) k (closure W)) atTop ∧
    limsup (fun i => areaMeasure (A i) k (closure W)) atTop ≤ areaMeasure K k (closure W) :=
  ⟨limsup_le_limsup (Eventually.of_forall fun _ => measure_mono subset_closure),
    FiniteMeasure.limsup_measure_closed_le_of_tendsto
      (((area_cont k).tendsto K).comp hA) isClosed_closure⟩

end CapillaryLp.Steiner
