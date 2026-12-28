import CapillaryLp.WeightedChart
import CapillaryLp.Ratio

/-! # The translated spherical measure -/
noncomputable section

open Set Metric Filter Topology
open scoped RealInnerProductSpace ContDiff

namespace CapillaryLp

variable {n : ℕ} {R : ℝ} {u v : E n → ℝ} {x y : E n}

open MeasureTheory Steiner
open scoped ENNReal

variable {K : Solid (n+1)} {z p : Space n} {S : Set (E n)} {k j : ℕ} {r : ℝ}

variable {f g : E n → ℝ} {e : E n → E (n+1)} {W : Set (E (n+1))}

def shiftDown (R : ℝ) (q : E (n+1)) := q - ambient n (pole n R)
def shiftUp (R : ℝ) (q : E (n+1)) := q + ambient n (pole n R)
def zeta (R : ℝ) (x : E n) := shiftDown R (direction x)
def coordinates (R : ℝ) (q : E (n+1)) := inverseChart R ((ambient n).symm q)
def normalCap (n : ℕ) (R : ℝ) := direction '' disk n R
def translatedCap (n : ℕ) (R : ℝ) := zeta R '' disk n R
def capWeight (R : ℝ) (q : E (n+1)) := 1 - ⟪ambient n (pole n R),shiftUp R q⟫

theorem shiftDown_iso (n : ℕ) (R : ℝ) : Isometry (shiftDown (n:=n) R) :=
  Isometry.of_dist_eq fun a b => by simp [shiftDown,dist_eq_norm]

theorem zeta_chart (R : ℝ) (x : E n) : zeta R x = ambient n (chart R x) := by
  rw [zeta,shiftDown,direction,chart,map_sub]

theorem zeta_meas (n : ℕ) (R : ℝ) : MeasurableEmbedding (zeta (n:=n) R) :=
  ((shiftDown_iso n R).continuous.measurable.measurableEmbedding
    (shiftDown_iso n R).injective).comp (direction_meas n)

@[simp] theorem coordinates_zeta (R : ℝ) (x : E n) :
    coordinates R (zeta R x) = x := by rw [coordinates,zeta_chart]; simp

@[simp] theorem shiftUp_zeta (R : ℝ) (x : E n) :
    shiftUp R (zeta R x) = direction x := sub_add_cancel _ _

@[simp] theorem capWeight_zeta (R : ℝ) (x : E n) :
    capWeight R (zeta R x) = ell R x := by
  rw [capWeight,shiftUp_zeta,inner_direction,ell,support,model]
  simp only [pole,plane,inner_zero_left,zero_add]
  field_simp [(w_pos x).ne']

theorem translated_eq (n : ℕ) (hR : 0 < R) :
    translatedCap n R = ambient n '' sphericalCap n R := by
  rw [← (chart_bijective n hR).image_eq,image_image,translatedCap]
  simp_rw [← zeta_chart]

theorem angular_finite_chart (S : Set (E n)) (hm : MeasurableSet S) :
    μHE[n] (direction '' S) ≠ ⊤ := by
  have hh := measure_ne_top (angular (E (n+1))) (direction '' S)
  have he : direction '' S ⊆ sphere 0 1 := by
    rintro _ ⟨x,_,rfl⟩
    exact mem_sphere_zero_iff_norm.mpr (direction_unit x)
  rw [angular_hausdorff,finrank_euclideanSpace_fin,Nat.add_sub_cancel,
    Measure.restrict_apply ((direction_meas n).measurableSet_image' hm),
    inter_eq_self_of_subset_left he] at hh
  exact hh

theorem translated_hausdorff (R : ℝ) (S : Set (E n)) :
    μHE[n] (zeta R '' S) = μHE[n] (direction '' S) := by
  rw [show zeta R '' S = shiftDown R '' (direction '' S) by rw [image_image]; rfl]
  exact (shiftDown_iso n R).euclideanHausdorffMeasure_image _

def sphericalDensity (x : E n) := w x * (Hess w x).det

theorem sphericalDensity_cont (n : ℕ) (R : ℝ) :
    ContinuousOn (sphericalDensity (n:=n)) (disk n R) :=
  (w_reg n R).cont.mul (det_w_cont n R)

theorem sphericalDensity_pos (x : E n) : 0 < sphericalDensity x :=
  mul_pos (w_pos x) (Hess_w_pos x).det_pos

theorem push_spherical (n : ℕ) (R : ℝ) :
    push R (zeta R) sphericalDensity =
      (μHE[n] : Measure (E (n+1))).restrict (translatedCap n R) := by
  refine push_restrict (zeta_meas n R) (sphericalDensity_cont n R)
    (fun x _ => (sphericalDensity_pos _).le) ?_
  intro S hs hm
  rw [measureReal_def,translated_hausdorff]
  exact ⟨angular_finite_chart S hm,hausdorff_chart hs hm⟩

theorem push_classical (h : Patch K R u) (hu : Cap R u) (hk : k ≤ n) :
    push R direction (fun x => w x * area k u x) =
      (areaMeasure K k).restrict (normalCap n R) :=
  push_restrict (direction_meas n) ((w_reg n R).cont.mul (area_cont hu.reg k))
    (fun x hx => (mul_pos (w_pos x) (area_pos hu k hx)).le)
    fun _ hs hm => ⟨measure_ne_top _ _,h.area_real hu hk hs hm⟩

end CapillaryLp

