import CapillaryLp.SubspaceBody
import CapillaryLp.LocalSteiner

/-! # The volume comparison in Lemma 3.7 -/
noncomputable section

open Set Metric Filter Topology MeasureTheory Module
open scoped ENNReal NNReal RealInnerProductSpace Pointwise

namespace CapillaryLp.Steiner

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {K : ConvexBody V} {L : Submodule ℝ V} {r : ℝ} {k l : ℕ}

theorem layer_projection (H : ConvexBody L) {y : L} {z : Lᗮ} (hr : r ≤ 1)
    (hx : (z:V)+y ∈ layer (ambient H) r) :
    y ∈ (H : Set L) + closedBall (0:L) 1 ∧ z ∈ closedBall (0:Lᗮ) r := by
  have hh := hx.2.le
  rw [ambient_gap] at hh
  have he := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero
    ((gap H y : L):V) (z:V) ((L.mem_orthogonal z).mp z.property _ (gap H y).2)
  change _ = ‖gap H y‖ * ‖gap H y‖ + ‖z‖ * ‖z‖ at he
  have hf := mul_self_le_mul_self (norm_nonneg _) hh
  rw [he] at hf
  have hy : ‖gap H y‖ ≤ r :=
    le_of_pow_le_pow_left₀ (by decide : (2:ℕ) ≠ 0) ((norm_nonneg _).trans hh)
      (by rw [pow_two,pow_two]; exact (le_add_of_nonneg_right (mul_self_nonneg _)).trans hf)
  have hz : ‖z‖ ≤ r :=
    le_of_pow_le_pow_left₀ (by decide : (2:ℕ) ≠ 0) ((norm_nonneg _).trans hh)
      (by rw [pow_two,pow_two]; exact (le_add_of_nonneg_left (mul_self_nonneg _)).trans hf)
  exact ⟨⟨_,foot_mem H y,gap H y,mem_closedBall_zero_iff.mpr (hy.trans hr),add_sub_cancel _ _⟩,
    mem_closedBall_zero_iff.mpr hz⟩

variable [MeasurableSpace V] [BorelSpace V]

theorem layer_product_bound (H : ConvexBody L) (hr : r ≤ 1) :
    volume (layer (ambient H) r) ≤
      volume ((H : Set L) + closedBall (0:L) 1) * volume (closedBall (0:Lᗮ) r) := by
  let S := (H : Set L) + closedBall (0:L) 1
  let T := closedBall (0:Lᗮ) r
  have hs : MeasurableSet S := (H.isCompact.add (isCompact_closedBall _ _)).measurableSet
  have ht : MeasurableSet T := measurableSet_closedBall
  have hm := layer_meas (ambient H) r
  rw [← lintegral_indicator_one hm,L.lintegral_eq_lintegral_lintegral_add
    ((measurable_one.indicator hm).aemeasurable),
    ← lintegral_indicator_const ht (volume S)]
  apply lintegral_mono
  intro z
  by_cases hz : z ∈ T
  · rw [indicator_of_mem hz,← lintegral_indicator_one hs]
    apply lintegral_mono
    intro y
    dsimp only
    by_cases hx : (z:V)+y ∈ layer (ambient H) r
    · rw [indicator_of_mem hx,indicator_of_mem (layer_projection H hr hx).1]
      exact le_rfl
    rw [indicator_of_notMem hx]
    exact bot_le
  rw [indicator_of_notMem hz]
  have h0 (y : L) : (z:V)+y ∉ layer (ambient H) r := fun hx =>
    hz (layer_projection H hr hx).2
  simp only [indicator_of_notMem (h0 _),lintegral_zero,le_refl]

theorem tube_upper (H : ConvexBody L) (hr : 0 < r) (hr' : r ≤ 1) :
    (tube (ambient H) r).real univ ≤
      (volume.real ((H : Set L) + closedBall (0:L) 1) * volume.real (ball (0:Lᗮ) 1)) *
        r ^ finrank ℝ Lᗮ := by
  have hf : volume ((H : Set L) + closedBall (0:L) 1) * volume (closedBall (0:Lᗮ) r) ≠ ⊤ :=
    ENNReal.mul_ne_top
    (H.isCompact.add (isCompact_closedBall (0:L) 1)).measure_lt_top.ne
    (isCompact_closedBall (0:Lᗮ) r).measure_lt_top.ne
  have he := ENNReal.toReal_mono hf (layer_product_bound H hr')
  rw [Measure.addHaar_closedBall volume _ hr.le,ENNReal.toReal_mul,ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (by positivity)] at he
  rw [measureReal_def,tube_mass,measureReal_def,measureReal_def]
  exact he.trans_eq (by ring)

theorem local_tube_lower (K : ConvexBody V) {W : Set V} (hW : MeasurableSet W)
    (hk : k < finrank ℝ V) (hr : 0 < r) :
    ((finrank ℝ V : ℝ)⁻¹ * ((finrank ℝ V).choose k : ℝ) * (areaMeasure K k).real W) *
      r^(finrank ℝ V - k) ≤ volume.real (parallelSet K r W) := by
  rw [standard_steiner K hr hW,Finset.mul_sum]
  have hi := Finset.single_le_sum (s:=Finset.range (finrank ℝ V))
    (f:=fun i => (finrank ℝ V : ℝ)⁻¹ *
      (((finrank ℝ V).choose i : ℝ) * r^(finrank ℝ V-i) * (areaMeasure K i).real W))
    (fun _ _ => by positivity) (Finset.mem_range.mpr hk)
  exact le_trans (le_of_eq (by ring)) hi

theorem area_vanish_by_tubes (hs : (K : Set V) ⊆ L) (hk : finrank ℝ L < k) :
    areaMeasure K k = 0 := by
  by_cases hd : k < finrank ℝ V
  · obtain ⟨H,rfl⟩ := subspace_rep hs
    ext W hW
    rw [FunLike.coe_zero,Pi.zero_apply]
    by_contra hn
    have hp := ENNReal.toReal_pos hn (measure_ne_top _ _)
    have hc := L.finrank_add_finrank_orthogonal
    let C := volume.real ((H : Set L) + closedBall (0:L) 1) * volume.real (ball (0:Lᗮ) 1)
    let d := k - finrank ℝ L
    have hd' : d ≠ 0 := (Nat.sub_pos_of_lt hk).ne'
    let c := (finrank ℝ V : ℝ)⁻¹ * ((finrank ℝ V).choose k : ℝ) *
      (areaMeasure (ambient H) k).real W
    have hpos : 0 < c := by
      have hv : 0 < finrank ℝ V := by omega
      have hh := Nat.choose_pos hd.le
      unfold c
      rw [measureReal_def]
      positivity
    have he : ∀ᶠ r in 𝓝[>] (0:ℝ), c ≤ C * r^d := by
      filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with r hr
      apply le_of_mul_le_mul_right _ (pow_pos hr.1 (finrank ℝ V - k))
      rw [mul_assoc C,← pow_add,show d+(finrank ℝ V-k) = finrank ℝ Lᗮ by unfold d; omega]
      refine (local_tube_lower _ hW hd hr.1).trans (le_trans ?_ (tube_upper _ hr.1 hr.2.le))
      rw [measureReal_def,parallel_volume _ hr.1 hW]
      exact ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono (subset_univ _))
    have ht : Tendsto (fun r : ℝ => C * r^d) (𝓝[>] 0) (𝓝 0) := by
      simpa only [Pi.pow_apply,id_eq,zero_pow hd',mul_zero] using
        ((continuous_id.pow d).const_mul C).continuousWithinAt (x:=(0:ℝ)) (s:=Ioi 0) |>.tendsto
    exact hpos.not_ge (ge_of_tendsto ht he)
  rw [areaMeasure,ite_eq_right hd]

end CapillaryLp.Steiner
