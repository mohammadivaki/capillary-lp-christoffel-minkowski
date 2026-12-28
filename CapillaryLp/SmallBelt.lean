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

theorem belt_compare (hl : finrank ℝ L < finrank ℝ V) (hk : k < finrank ℝ L)
    (hz : z ∈ roundCap z δ) (hi : Ioo a b ⊆ angles) (hab : a < b)
    (hb : b < π/2) (hc : areaMeasure (ambient H) k (capBelt L z δ a b) ≤ C * angular V (capBelt L z δ a b)) :
    ratio (finrank ℝ V) (finrank ℝ L) k * areaMeasure H k (sphere 0 1) ≤
      C * angular L (sphere 0 1) * ENNReal.ofReal (sin b ^ k) := by
  have hd : roundCap z δ ⊆ sphere 0 1 := fun _ h => h.1
  have hm := openSphere_meas hd (cap_open _ _)
  have hp := openSphere_pos hd (cap_open _ _) ⟨z,hz⟩
  rw [capBelt,belt_area_angular H hl hk hd hm hi,
    angular_belt hl (by omega) hd hm hi] at hc
  let t := angular Lᗮ (roundCap z δ) *
    angleMass (finrank ℝ L-1-k) (finrank ℝ Lᗮ-1) (Ioo a b)
  have ht : t ≠ 0 := (ENNReal.mul_pos hp.ne' (angleMass_pos hi hab _ _).ne').ne'
  have ht' : t ≠ ⊤ := ENNReal.mul_ne_top (measure_ne_top _ _) (angleMass_finite hi _ _)
  have he : t * (ratio (finrank ℝ V) (finrank ℝ L) k * areaMeasure H k (sphere 0 1)) ≤
      t * (C * angular L (sphere 0 1) * ENNReal.ofReal (sin b ^ k)) := by
    have hc' := hc.trans (mul_le_mul_right (mul_le_mul_right
        (angleMass_compare (e:=finrank ℝ Lᗮ-1) hi hb
          (show k ≤ finrank ℝ L-1 by omega)) _) _)
    refine le_trans (le_of_eq ?_) (le_trans hc' (le_of_eq ?_))
    · unfold t
      ac_rfl
    · unfold t
      ac_rfl
  have hh := mul_le_mul_right he t⁻¹
  simpa only [← mul_assoc t⁻¹ t,ENNReal.inv_mul_cancel ht ht',one_mul] using hh

/-- First let the outer angle decrease to the inner angle, then let the inner angle
decrease to zero. -/
theorem belt_limits (hk : 0 < k) (hθ : 0 < θ) (hc : C ≠ ⊤)
    {B : ℝ≥0∞}
    (h : ∀ a b : ℝ, 0 < a → a < b → b < θ → B ≤ C * ENNReal.ofReal (sin b ^ k)) :
    B ≤ 0 := by
  have ht (a : ℝ) : Tendsto (fun b => C * ENNReal.ofReal (sin b ^ k))
      (𝓝[>] a) (𝓝 (C * ENNReal.ofReal (sin a ^ k))) :=
    ENNReal.Tendsto.mul tendsto_const_nhds (Or.inr ENNReal.ofReal_ne_top)
      (((ENNReal.continuous_ofReal.comp (continuous_sin.pow k)).tendsto a).mono_left
        nhdsWithin_le_nhds) (Or.inr hc)
  have he (a : ℝ) (ha : a ∈ Ioo 0 θ) : B ≤ C * ENNReal.ofReal (sin a ^ k) := by
    refine ge_of_tendsto (ht a) ?_
    filter_upwards [Ioo_mem_nhdsGT ha.2] with b hb
    exact h a b ha.1 hb.1 hb.2
  have hu := ge_of_tendsto (ht 0) ((eventually_mem_set.mpr
    (Ioo_mem_nhdsGT hθ)).mono he)
  simpa only [sin_zero,zero_pow hk.ne',ENNReal.ofReal_zero,mul_zero] using hu

end CapillaryLp.Steiner
