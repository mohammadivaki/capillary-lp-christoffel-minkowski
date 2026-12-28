import CapillaryLp.BeltFormula
import CapillaryLp.OpenBelt

/-! # Spherical area of a belt and the comparison of the angular integrals -/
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

theorem origin_area (hd : 0 < finrank ℝ V) :
    areaMeasure (0 : ConvexBody V) 0 = angular V := by
  let d := finrank ℝ V - 1
  have hd' : d < finrank ℝ V := by unfold d; omega
  let B : ℕ → Measure V := fun j => if j = d then angular V else 0
  have he : Expansion 0 B := by
    intro r hr
    rw [Finset.sum_eq_single_of_mem d (Finset.mem_range.mpr hd')
      (by intros i _ hi; simp [B,hi])]
    have hg : gap (0 : ConvexBody V) = id := by
      funext x
      have hz : foot 0 x = 0 := foot_mem 0 x
      rw [gap,hz,sub_zero,id]
    ext W hw
    rw [tube_apply _ _ hw,hg,Set.preimage_id,sector_volume hr hw,smul_apply,smul_eq_mul]
    simp [B,d]
  rw [areaMeasure,ite_eq_left hd,Nat.sub_zero,(expansion _).unique he hd']
  simp [B,d]

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
theorem ambient_zero (L : Submodule ℝ V) : ambient (0 : ConvexBody L) = 0 := by
  apply ConvexBody.ext
  change Subtype.val '' ({0} : Set L) = ({0} : Set V)
  simp

theorem belt_area_angular (H : ConvexBody L)
    (hl : finrank ℝ L < finrank ℝ V) (hk : k < finrank ℝ L)
    (hd : D ⊆ sphere 0 1) (hm : MeasurableSet D) (hi : Ioo a b ⊆ angles) :
    areaMeasure (ambient H) k (belt L (sphere 0 1) D (Ioo a b)) =
      ratio (finrank ℝ V) (finrank ℝ L) k * angular Lᗮ D *
        areaMeasure H k (sphere 0 1) * angleMass (finrank ℝ L-1-k) (finrank ℝ Lᗮ-1) (Ioo a b) := by
  rw [belt_area H hl hk (Subset.refl _) hd hi isClosed_sphere.measurableSet hm measurableSet_Ioo,
    angular_hausdorff,Measure.restrict_apply hm,inter_eq_left.mpr hd]

theorem angular_belt (hl : finrank ℝ L < finrank ℝ V) (hn : 0 < finrank ℝ L)
    (hd : D ⊆ sphere 0 1) (hm : MeasurableSet D) (hi : Ioo a b ⊆ angles) :
    angular V (belt L (sphere 0 1) D (Ioo a b)) =
      angular Lᗮ D * angular L (sphere 0 1) *
        angleMass (finrank ℝ L-1) (finrank ℝ Lᗮ-1) (Ioo a b) := by
  have he := belt_area_angular (0:ConvexBody L) hl hn hd hm hi
  rw [ambient_zero,origin_area (hn.trans hl),origin_area hn] at he
  simpa [ratio] using he

theorem angleMass_finite (hi : Ioo a b ⊆ angles) (j e : ℕ) :
    angleMass j e (Ioo a b) ≠ ⊤ := by
  have he : angleMass j e (Ioo a b) ≤ ∫⁻ _ in Ioo a b, (1:ℝ≥0∞) := by
    apply setLIntegral_mono' measurableSet_Ioo
    intro β hβ
    have hs := (angles_sin (hi hβ)).le
    have hc := (angles_cos (hi hβ)).le
    apply ENNReal.ofReal_le_one.mpr
    exact (mul_le_of_le_one_left (pow_nonneg hc e)
      (pow_le_one₀ hs (sin_le_one β))).trans (pow_le_one₀ hc (cos_le_one β))
  rw [setLIntegral_const,one_mul] at he
  exact ne_top_of_le_ne_top (by simp) he

theorem angleMass_compare (hi : Ioo a b ⊆ angles) (hb : b < π/2) (hk : k ≤ m) :
    angleMass m e (Ioo a b) ≤ ENNReal.ofReal (sin b ^ k) * angleMass (m-k) e (Ioo a b) := by
  rw [angleMass,angleMass,← lintegral_const_mul _ (density_meas _ _)]
  apply setLIntegral_mono' measurableSet_Ioo
  intro β hβ
  have hs := (angles_sin (hi hβ)).le
  have hc := (angles_cos (hi hβ)).le
  have hsin : sin β ≤ sin b := sin_le_sin_of_le_of_le_pi_div_two
    (le_trans (by linarith [pi_pos]) (hi hβ).1.le) hb.le hβ.2.le
  rw [density,density,← ENNReal.ofReal_mul (pow_nonneg (hs.trans hsin) _)]
  apply ENNReal.ofReal_le_ofReal
  calc
    _ = sin β ^ k * (sin β ^ (m-k) * cos β ^ e) := by
      rw [← mul_assoc,← pow_add,Nat.add_sub_of_le hk]
    _ ≤ _ := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hs hsin _) (by positivity)

end CapillaryLp.Steiner
