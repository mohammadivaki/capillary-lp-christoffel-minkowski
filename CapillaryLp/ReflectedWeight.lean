import CapillaryLp.ReflectedLimit
import CapillaryLp.SphericalRegion

/-! # The prescribed measure on the cap of the reflected body -/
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

theorem push_angular (n : ℕ) (R : ℝ) :
    push R direction sphericalDensity =
      (angular (E (n+1))).restrict (normalCap n R) :=
  push_restrict (direction_meas n) (sphericalDensity_cont n R)
    (fun x _ => (sphericalDensity_pos x).le)
    fun _ hs hm => ⟨measure_ne_top _ _,angular_chart hs hm⟩

theorem weighted (hk : k ≤ n) (hu : Solves R k Q φ u) (h : Patch K R u) :
    ((areaMeasure K k).restrict (normalCap n R)).withDensity
        (fun q => ENNReal.ofReal (K.innerSupportFun q ^ (1-Q))) =
      ((angular (E (n+1))).restrict (normalCap n R)).withDensity
        (fun q => ENNReal.ofReal (φ (coordinates R (shiftDown R q)) / n.choose k)) := by
  let g : E n → ℝ := fun x => sphericalDensity x * (φ x / n.choose k)
  rw [← push_classical h hu.cap hk,← push_angular]
  trans push R direction g
  · symm
    refine push_weight (direction_meas n) ((w_reg n R).cont.mul (area_cont hu.cap.reg k))
      (fun x hx => (mul_pos (w_pos x) (area_pos hu.cap k hx)).le) ?_
    intro x hx
    have hc : 0 < (n.choose k : ℝ) := by exact_mod_cast Nat.choose_pos hk
    have hd := (Hess_w_pos x).det_pos
    have hs := CapillaryLp.support_pos hu.pos x hx
    have hp := Real.rpow_pos_of_pos hs (Q-1)
    have he := hu.eqn x hx
    rw [sigma,div_eq_iff hd.ne'] at he
    rw [patch_support h hx,show 1-Q = -(Q-1) by ring,Real.rpow_neg hs.le]
    unfold g sphericalDensity
    simp only [Pi.mul_apply]
    field_simp
    linear_combination - w x * he
  · refine push_weight (direction_meas n) (sphericalDensity_cont n R)
      (fun x _ => (sphericalDensity_pos x).le) ?_
    intro x _
    change _ = _ * (φ (coordinates R (zeta R x)) / _)
    rw [coordinates_zeta]

theorem prescribed (hk : k ≤ n) (hu : Solves R k Q φ u) (h : Patch K R u)
    (hs : W ⊆ normalCap n R) (hm : MeasurableSet W) :
    (∫⁻ q in W, ENNReal.ofReal (K.innerSupportFun q ^ (1-Q)) ∂areaMeasure K k) =
      ∫⁻ q in W, ENNReal.ofReal (φ (coordinates R (shiftDown R q)) / n.choose k)
        ∂angular (E (n+1)) := by
  have he := congrArg (fun μ : Measure (E (n+1)) => μ W) (weighted hk hu h)
  simpa only [withDensity_apply _ hm,Measure.restrict_restrict hm,inter_eq_left.mpr hs] using he

theorem bounds (hk : k ≤ n) (hu : Solves R k Q φ u) (h : Patch K R u)
    (hφ : Between R l H φ) (hs : W ⊆ normalCap n R) (hm : MeasurableSet W) :
    ENNReal.ofReal (l / (n.choose k:ℝ)) * angular (E (n+1)) W ≤
      (∫⁻ q in W, ENNReal.ofReal (K.innerSupportFun q ^ (1-Q)) ∂areaMeasure K k) ∧
    (∫⁻ q in W, ENNReal.ofReal (K.innerSupportFun q ^ (1-Q)) ∂areaMeasure K k) ≤
      ENNReal.ofReal (H / (n.choose k:ℝ)) * angular (E (n+1)) W := by
  have hq (q : E (n+1)) (hq : q ∈ W) :
      l ≤ φ (coordinates R (shiftDown R q)) ∧ φ (coordinates R (shiftDown R q)) ≤ H := by
    obtain ⟨x,hx,rfl⟩ := hs hq
    change l ≤ φ (coordinates R (zeta R x)) ∧ φ (coordinates R (zeta R x)) ≤ H
    simpa using hφ x hx
  rw [prescribed hk hu h hs hm,← setLIntegral_const,← setLIntegral_const]
  exact ⟨setLIntegral_mono' hm fun q hq' => ENNReal.ofReal_le_ofReal
      (div_le_div_of_nonneg_right (hq q hq').1 (by positivity)),
    setLIntegral_mono' hm fun q hq' => ENNReal.ofReal_le_ofReal
      (div_le_div_of_nonneg_right (hq q hq').2 (by positivity))⟩


end Double

end CapillaryLp

