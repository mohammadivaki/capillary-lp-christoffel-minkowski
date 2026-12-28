import CapillaryLp.TranslatedCap

/-! # The capillary area measure, Definition 2.7 -/
noncomputable section

open Set Metric Filter Topology
open scoped RealInnerProductSpace ContDiff

namespace CapillaryLp

variable {n : ℕ} {R : ℝ} {u v : E n → ℝ} {x y : E n}

open MeasureTheory Steiner
open scoped ENNReal

variable {K : Solid (n+1)} {z p : Space n} {S : Set (E n)} {k j : ℕ} {r : ℝ}

variable {f g : E n → ℝ} {e : E n → E (n+1)} {W : Set (E (n+1))}

def capillaryMeasure (R : ℝ) (k : ℕ) (u : E n → ℝ) : Measure (E (n+1)) :=
  push R (zeta R) (fun x => model R x * area k u x)

theorem capillary_finite (hR : 0 < R) (hu : Cap R u) (k : ℕ) :
    IsFiniteMeasure (capillaryMeasure R k u) :=
  push_finite (zeta_meas n R) ((model_cap n R).reg.cont.mul (area_cont hu.reg k))
    (fun x hx => (mul_pos (model_pos hR x) (area_pos hu k hx)).le)

theorem capillary_chart (hR : 0 < R) (hu : Cap R u) (k : ℕ)
    (hs : S ⊆ disk n R) (hm : MeasurableSet S) :
    (capillaryMeasure R k u).real (zeta R '' S) = ∫ x in S, model R x * area k u x :=
  push_image (zeta_meas n R) ((model_cap n R).reg.cont.mul (area_cont hu.reg k))
    (fun x hx => (mul_pos (model_pos hR x) (area_pos hu k hx)).le) hs hm

theorem capillary_mass (hR : 0 < R) (hu : Cap R u) (k : ℕ) :
    (capillaryMeasure R k u).real (translatedCap n R) = pairing R k (model R) u :=
  capillary_chart hR hu k (Subset.refl _) measurableSet_closedBall

theorem capillary_density (hk : k ≤ n) (R : ℝ) (u : E n → ℝ) :
    capillaryMeasure R k u =
      ((μHE[n] : Measure (E (n+1))).restrict (translatedCap n R)).withDensity
        (fun q => ENNReal.ofReal
          (capWeight R q * sigma k u (coordinates R q) / (n.choose k : ℝ))) := by
  rw [← push_spherical]
  refine push_weight (zeta_meas n R) (sphericalDensity_cont n R)
    (fun x _ => (sphericalDensity_pos _).le) ?_
  intro x _
  rw [capWeight_zeta,coordinates_zeta,ell,support,sphericalDensity,sigma]
  have hc : 0 < (n.choose k : ℝ) := by exact_mod_cast Nat.choose_pos hk
  have hd := (Hess_w_pos x).det_pos
  have hw := w_pos x
  field_simp

theorem capillary_ac (hk : k ≤ n) (R : ℝ) (u : E n → ℝ) :
    capillaryMeasure R k u ≪ (μHE[n] : Measure (E (n+1))).restrict (translatedCap n R) := by
  rw [capillary_density hk]
  exact withDensity_absolutelyContinuous _ _

theorem Patch.capillary_weight (h : Patch K R u) (hu : Cap R u) (hk : k ≤ n) :
    capillaryMeasure R k u =
      (((areaMeasure K k).restrict (normalCap n R)).map (shiftDown R)).withDensity
        (fun q => ENNReal.ofReal (capWeight R q)) := by
  rw [← push_classical h hu hk,push,
    Measure.map_map (shiftDown_iso n R).continuous.measurable (direction_meas n).measurable]
  refine push_weight (zeta_meas n R) ((w_reg n R).cont.mul (area_cont hu.reg k))
    (fun x hx => (mul_pos (w_pos x) (area_pos hu k hx)).le) ?_
  intro x _
  rw [capWeight_zeta,ell,support]
  change model R x * area k u x = w x * area k u x * (model R x / w x)
  field_simp [(w_pos x).ne']

end CapillaryLp

