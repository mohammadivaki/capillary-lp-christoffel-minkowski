import CapillaryLp.AngularBelt
import CapillaryLp.AreaLimit
import CapillaryLp.SubspaceMass

/-! # The incompatible rates of decay of the two measures near a normal sphere -/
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

omit [MeasurableSpace V] [BorelSpace V] in
theorem belt_nonempty (hn : 0 < finrank ℝ L) (hz : z ∈ roundCap z δ) (hab : a < b) :
    (capBelt L z δ a b).Nonempty := by
  let _ : Nontrivial L := finrank_pos_iff.mp hn
  obtain ⟨ξ,hξ⟩ := (NormedSpace.sphere_nonempty (x:=(0:L))).mpr zero_le_one
  obtain ⟨β,hβ⟩ := nonempty_Ioo.mpr hab
  exact ⟨_,ξ,hξ,z,hz,β,hβ,rfl⟩

theorem angleMass_lower (ha : 0 < a) (hi : Ioo a b ⊆ angles) (hk : k ≤ m) :
    ENNReal.ofReal (sin a ^ k) * angleMass (m-k) e (Ioo a b) ≤ angleMass m e (Ioo a b) := by
  rw [angleMass,angleMass,← lintegral_const_mul _ (density_meas _ _)]
  apply setLIntegral_mono' measurableSet_Ioo
  intro β hβ
  have hs := (angles_sin (hi hβ)).le
  have hc := (angles_cos (hi hβ)).le
  have hp := (angles_sin (show a ∈ angles from ⟨ha,hβ.1.trans (hi hβ).2⟩)).le
  have hsin := sin_le_sin_of_le_of_le_pi_div_two (le_trans (by linarith [pi_pos]) ha.le)
    (hi hβ).2.le hβ.1.le
  rw [density,density,← ENNReal.ofReal_mul (pow_nonneg hp _)]
  apply ENNReal.ofReal_le_ofReal
  calc
    _ ≤ sin β ^ k * (sin β ^ (m-k) * cos β ^ e) :=
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hp hsin _) (by positivity)
    _ = _ := by rw [← mul_assoc,← pow_add,Nat.add_sub_of_le hk]

def angleRatio (m e k : ℕ) (a b : ℝ) :=
  angleMass m e (Ioo a b) / angleMass (m-k) e (Ioo a b)

theorem angleRatio_limit (ha : a ∈ angles) (hk : k ≤ m) (e : ℕ) :
    Tendsto (angleRatio m e k a) (𝓝[>] a) (𝓝 (ENNReal.ofReal (sin a ^ k))) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (((ENNReal.continuous_ofReal.comp (continuous_sin.pow k)).tendsto a).mono_left
      nhdsWithin_le_nhds) ?_ ?_
  · filter_upwards [Ioo_mem_nhdsGT ha.2] with b hb
    have hi := Ioo_subset_Ioo ha.1.le hb.2.le
    exact (ENNReal.le_div_iff_mul_le (Or.inl (angleMass_pos hi hb.1 _ _).ne')
      (Or.inl (angleMass_finite hi _ _))).mpr (angleMass_lower ha.1 hi hk)
  filter_upwards [Ioo_mem_nhdsGT ha.2] with b hb
  have hi := Ioo_subset_Ioo ha.1.le hb.2.le
  exact (ENNReal.div_le_iff (angleMass_pos hi hb.1 _ _).ne'
    (angleMass_finite hi _ _)).mpr (angleMass_compare hi hb.2 hk)

theorem belt_compare (hl : finrank ℝ L < finrank ℝ V) (hk : k < finrank ℝ L)
    (hz : z ∈ roundCap z δ) (hi : Ioo a b ⊆ angles) (hab : a < b)
    (hc : areaMeasure (ambient H) k (capBelt L z δ a b) ≤ C * angular V (capBelt L z δ a b)) :
    ratio (finrank ℝ V) (finrank ℝ L) k * areaMeasure H k (sphere 0 1) ≤
      C * angular L (sphere 0 1) * angleRatio (finrank ℝ L-1) (finrank ℝ Lᗮ-1) k a b := by
  have hd : roundCap z δ ⊆ sphere 0 1 := fun _ h => h.1
  have hm := openSphere_meas hd (cap_open _ _)
  have hp := openSphere_pos hd (cap_open _ _) ⟨z,hz⟩
  rw [capBelt,belt_area_angular H hl hk hd hm hi,
    angular_belt hl (by omega) hd hm hi] at hc
  rw [angleRatio,div_eq_mul_inv,← mul_assoc,← div_eq_mul_inv]
  apply (ENNReal.le_div_iff_mul_le (Or.inl (angleMass_pos hi hab _ _).ne')
    (Or.inl (angleMass_finite hi _ _))).mpr
  let t := angular Lᗮ (roundCap z δ)
  suffices hh : t * (ratio (finrank ℝ V) (finrank ℝ L) k * areaMeasure H k (sphere 0 1) *
      angleMass (finrank ℝ L-1-k) (finrank ℝ Lᗮ-1) (Ioo a b)) ≤
      t * (C * angular L (sphere 0 1) * angleMass (finrank ℝ L-1) (finrank ℝ Lᗮ-1) (Ioo a b)) by
    have hu := mul_le_mul_right hh t⁻¹
    have hz' : t⁻¹ * t = 1 := ENNReal.inv_mul_cancel hp.ne' (measure_ne_top _ _)
    simpa only [← mul_assoc t⁻¹ t,hz',one_mul] using hu
  unfold t
  exact le_trans (le_of_eq (by ac_rfl)) (hc.trans_eq (by ac_rfl))

/-- First let the outer angle decrease to the inner angle, then let the inner angle
decrease to zero. -/
theorem belt_limits (hk : 0 < k) (hm : k ≤ m) (hθ : θ ∈ angles) (hc : C ≠ ⊤)
    {B : ℝ≥0∞}
    (h : ∀ a b : ℝ, 0 < a → a < b → b < θ → B ≤ C * angleRatio m e k a b) :
    B ≤ 0 := by
  have he (a : ℝ) (ha : a ∈ Ioo 0 θ) : B ≤ C * ENNReal.ofReal (sin a ^ k) := by
    have ht := angleRatio_limit (show a ∈ angles from ⟨ha.1,ha.2.trans hθ.2⟩) hm e
    refine ge_of_tendsto (ENNReal.Tendsto.const_mul ht (Or.inr hc)) ?_
    filter_upwards [Ioo_mem_nhdsGT ha.2] with b hb
    exact h a b ha.1 hb.1 hb.2
  have ht := ENNReal.Tendsto.const_mul
    (((ENNReal.continuous_ofReal.comp (continuous_sin.pow k)).tendsto 0).mono_left
      (nhdsWithin_le_nhds (s:=Ioi 0))) (Or.inr hc)
  have hu := ge_of_tendsto ht ((eventually_mem_set.mpr
    (Ioo_mem_nhdsGT hθ.1)).mono he)
  simpa only [Function.comp_apply,Pi.pow_apply,sin_zero,zero_pow hk.ne',ENNReal.ofReal_zero,mul_zero] using hu

end CapillaryLp.Steiner
