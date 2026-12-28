import CapillaryLp.ReflectedWeight
import CapillaryLp.BeltSupport

/-! # Bounds for the classical area measure on spherical sets -/
noncomputable section

open Set Metric Filter Topology
open scoped RealInnerProductSpace ContDiff

namespace CapillaryLp

variable {n : ℕ} {R : ℝ} {u v : E n → ℝ} {x y : E n}

variable {S T Ω : Set (E n)} {F G : E n → E n} {f g : E n → ℝ} {θ : ℝ} {k : ℕ}

open MeasureTheory Steiner
open scoped Pointwise

namespace Double

variable {K : Solid (n+1)} {z w₀ : Space n} {q : E (n+1)} {a b c M p : ℝ}

open scoped ENNReal
variable {W : Set (E (n+1))} {φ : E n → ℝ} {Q l H : ℝ}

def bound (n k : ℕ) (H M p : ℝ) :=
  (ENNReal.ofReal (M^(1-p)))⁻¹ * ENNReal.ofReal (H / (n.choose k:ℝ))

theorem bound_finite (n k : ℕ) (H p : ℝ) (hm : 0 < M) : bound n k H M p ≠ ⊤ :=
  ENNReal.mul_ne_top (ENNReal.inv_ne_top.mpr (ENNReal.ofReal_pos.mpr
    (Real.rpow_pos_of_pos hm _)).ne') ENNReal.ofReal_ne_top

theorem bound_pos (hk : k ≤ n) (hl : 0 < l) (M p : ℝ) : 0 < bound n k l M p :=
  ENNReal.mul_pos (ENNReal.inv_ne_zero.mpr ENNReal.ofReal_ne_top)
    (ENNReal.ofReal_pos.mpr (div_pos hl (by exact_mod_cast Nat.choose_pos hk))).ne'

theorem area_upper (hk : k ≤ n) (hu : Solves R k Q φ u) (h : Patch K R u)
    (hφ : Between R l H φ) (hQ : Q ∈ Icc 1 p) (hM : 1 ≤ M)
    (hm : ∀ x ∈ disk n R, support u x ≤ M)
    (hs : W ⊆ normalCap n R) (hw : MeasurableSet W) :
    areaMeasure K k W ≤ bound n k H M p * angular (E (n+1)) W := by
  let t := ENNReal.ofReal (M^(1-p))
  have ht : t ≠ 0 := (ENNReal.ofReal_pos.mpr
    (Real.rpow_pos_of_pos (zero_lt_one.trans_le hM) _)).ne'
  have he : t * areaMeasure K k W ≤ ENNReal.ofReal (H / (n.choose k:ℝ)) * angular (E (n+1)) W := by
    refine le_trans ?_ (bounds hk hu h hφ hs hw).2
    rw [← setLIntegral_const]
    apply setLIntegral_mono' hw
    intro q hq
    obtain ⟨x,hx,rfl⟩ := hs hq
    rw [patch_support h hx]
    exact ENNReal.ofReal_le_ofReal ((Real.rpow_le_rpow_of_exponent_le hM
      (sub_le_sub_left hQ.2 1)).trans
        (Real.rpow_le_rpow_of_nonpos (CapillaryLp.support_pos hu.pos _ hx) (hm x hx)
          (sub_nonpos.mpr hQ.1)))
  have hh := mul_le_mul_right he t⁻¹
  rw [← mul_assoc,ENNReal.inv_mul_cancel ht ENNReal.ofReal_ne_top,one_mul,← mul_assoc] at hh
  exact hh

theorem area_lower (hk : k ≤ n) (hu : Solves R k Q φ u) (h : Patch K R u)
    (hφ : Between R l H φ) (hQ : Q ∈ Icc 1 p) (hc : 0 < c)
    (hm : ∀ q ∈ W, c ≤ K.innerSupportFun q)
    (hs : W ⊆ normalCap n R) (hw : MeasurableSet W) :
    bound n k l (min c 1) p * angular (E (n+1)) W ≤ areaMeasure K k W := by
  let t := ENNReal.ofReal ((min c 1)^(1-p))
  have hp := lt_min hc zero_lt_one
  have ht : t ≠ 0 := (ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos hp _)).ne'
  have he : ENNReal.ofReal (l / (n.choose k:ℝ)) * angular (E (n+1)) W ≤ t * areaMeasure K k W := by
    refine le_trans (bounds hk hu h hφ hs hw).1 ?_
    rw [← setLIntegral_const]
    apply setLIntegral_mono' hw
    intro q hq
    exact ENNReal.ofReal_le_ofReal ((Real.rpow_le_rpow_of_nonpos hp
      ((min_le_left _ _).trans (hm q hq)) (sub_nonpos.mpr hQ.1)).trans
        (Real.rpow_le_rpow_of_exponent_ge hp (min_le_right _ _) (sub_le_sub_left hQ.2 1)))
  have hh := mul_le_mul_right he t⁻¹
  rw [← mul_assoc,← mul_assoc,ENNReal.inv_mul_cancel ht ENNReal.ofReal_ne_top,one_mul] at hh
  exact hh

theorem cap_inclusion (n : ℕ) (hθ : Acute θ) :
    roundCap (vertical n) θ ⊆ normalCap n (Real.tan θ) :=
  fun _ h => (mem_normalCap hθ).mpr ⟨mem_sphere_zero_iff_norm.mp h.1,h.2.le⟩


end Double

end CapillaryLp

