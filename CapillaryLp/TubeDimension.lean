import CapillaryLp.SubspaceBody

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

theorem tube_lower (K : ConvexBody V) (hl : l < finrank ℝ V) (hr : 0 < r) :
    (term K l).real univ / (l+1:ℝ) * r^(l+1) ≤ (tube K r).real univ := by
  rw [pow_succ,← mul_assoc,← le_div_iff₀ hr,(expansion K).real hr]
  exact Finset.single_le_sum (f:=fun i => (term K i).real univ / (i+1:ℝ) * r^i)
    (fun _ _ => by positivity) (Finset.mem_range.mpr hl)

theorem too_small (H : ConvexBody L) (hl : l+1 < finrank ℝ Lᗮ) : term (ambient H) l = 0 := by
  have hrank := L.finrank_add_finrank_orthogonal
  let C := volume.real ((H : Set L) + closedBall (0:L) 1) * volume.real (ball (0:Lᗮ) 1)
  let d := finrank ℝ Lᗮ - (l+1)
  have hd : d ≠ 0 := (Nat.sub_pos_of_lt hl).ne'
  let c := (term (ambient H) l).real univ / (l+1:ℝ)
  have hc : ∀ᶠ r in 𝓝[>] (0:ℝ), c ≤ C * r^d := by
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with r hr
    apply le_of_mul_le_mul_right _ (pow_pos hr.1 (l+1))
    rw [mul_assoc,← pow_add,show d+(l+1) = finrank ℝ Lᗮ by exact Nat.sub_add_cancel hl.le]
    exact (tube_lower _ (by omega) hr.1).trans (tube_upper _ hr.1 hr.2.le)
  have ht : Tendsto (fun r : ℝ => C * r^d) (𝓝[>] 0) (𝓝 0) := by
    simpa only [Pi.pow_apply,id_eq,zero_pow hd,mul_zero] using
      ((continuous_id.pow d).const_mul C).continuousWithinAt (x:=(0:ℝ)) (s:=Ioi 0) |>.tendsto
  have hz := (div_le_iff₀ (by positivity : 0 < (l:ℝ)+1)).mp (ge_of_tendsto ht hc)
  rw [zero_mul] at hz
  exact Measure.measure_univ_eq_zero.mp ((measureReal_eq_zero_iff (measure_ne_top _ _)).mp
    (hz.antisymm measureReal_nonneg))

theorem area_vanish_by_tubes (hs : (K : Set V) ⊆ L) (hk : finrank ℝ L < k) :
    areaMeasure K k = 0 := by
  by_cases hd : k < finrank ℝ V
  · obtain ⟨H,rfl⟩ := subspace_rep hs
    have hc := L.finrank_add_finrank_orthogonal
    rw [areaMeasure,ite_eq_left hd,too_small H (by omega),smul_zero]
  rw [areaMeasure,ite_eq_right hd]

end CapillaryLp.Steiner
