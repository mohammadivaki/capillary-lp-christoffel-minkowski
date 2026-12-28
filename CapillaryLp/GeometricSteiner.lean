import CapillaryLp.SurfaceArea

/-! # The capillary local Steiner formula in Euclidean space -/
noncomputable section

open Set Metric Filter Topology
open scoped RealInnerProductSpace ContDiff

namespace CapillaryLp

variable {n : ℕ} {R : ℝ} {u v : E n → ℝ} {x y : E n}

open MeasureTheory Steiner
open scoped ENNReal

variable {K : Solid (n+1)} {z p : Space n} {S : Set (E n)} {k j : ℕ} {r : ℝ}

variable {f g : E n → ℝ} {e : E n → E (n+1)} {W : Set (E (n+1))}

def vertical (n : ℕ) := ambient n (0,1)
def upperHalf (n : ℕ) := {q : E (n+1) | 0 ≤ ⟪q,vertical n⟫}

theorem vertical_component (z : Space n) : ⟪ambient n z,vertical n⟫ = z.2 := by
  rw [vertical,ambient_inner]
  simp [dot]

def capLayer (R : ℝ) (u : E n → ℝ) (W : Set (E (n+1))) (r : ℝ) :=
  {z ∈ upperHalf n | ∃ q ∈ sheet R u, ∃ t ∈ Ioo (0:ℝ) r,
    z = q + t • capGauss R u q ∧ capGauss R u q ∈ W}

theorem sweep_model_ambient (R : ℝ) (u : E n → ℝ) (x : E n) (t : ℝ) :
    ambient n (sweep u (model R) (x,t)) = position u x + t • zeta R x := by
  simp only [sweep,map_add,map_smul,zeta_chart,chart_model,position]

theorem capLayer_param (hn : 0 < n) (hu : Cap R u) (W : Set (E (n+1))) (r : ℝ) :
    capLayer R u W r = ambient n ''
      (sweep u (model R) '' ((zeta R ⁻¹' W ∩ disk n R) ×ˢ Ioo 0 r)) := by
  ext q
  constructor
  · rintro ⟨_,_,⟨x,hx,rfl⟩,t,ht,rfl,hw⟩
    rw [capGauss_position hu hx] at hw ⊢
    exact ⟨_,⟨(x,t),⟨⟨hw,hx⟩,ht⟩,rfl⟩,sweep_model_ambient R u x t⟩
  · rintro ⟨_,⟨⟨x,t⟩,⟨⟨hw,hx⟩,ht⟩,rfl⟩,rfl⟩
    refine ⟨?_,_,⟨x,hx,rfl⟩,t,ht,?_⟩
    · change 0 ≤ ⟪ambient n _,vertical n⟫
      rw [vertical_component,sweep_apply hu.reg (model_cap n R).reg hx]
      exact (hu.add ((model_cap n R).smul ht.1)).height_nn hn hx
    · rw [capGauss_position hu hx]
      exact ⟨sweep_model_ambient _ _ _ _,hw⟩

theorem lemma_2_6 (hn : 0 < n) (hR : 0 < R) (hu : Cap R u) (hW : MeasurableSet W)
    (hr : 0 < r) :
    volume.real (capLayer R u W r) =
      ∑ j ∈ Finset.range (n+1), r^(n+1-j) / (n+1-j:ℝ) *
        ∫ q in sheet R u ∩ capGauss R u ⁻¹' W, curvatureWeight R u (n-j) q ∂μHE[n] := by
  have hm := ((zeta_meas n R).measurable hW).inter (disk_compact n R).measurableSet
  rw [capLayer_param hn hu,measureReal_def,ambient_volume,← measureReal_def,
    local_steiner hn hR hu inter_subset_right hm hr,← Finset.sum_range_reflect]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hj' := Finset.mem_range.mp hj
  rw [Nat.add_sub_cancel,curvature_integral hu hW,
    show n-j+1 = n+1-j by omega,Nat.cast_sub (by omega : j ≤ n)]
  ring

theorem capillary_image_integral (hR : 0 < R) (hu : Cap R u) (hk : k ≤ n)
    (hW : MeasurableSet W) :
    (capillaryMeasure R k u).real W = (n.choose k : ℝ)⁻¹ *
      ∫ q in sheet R u ∩ capGauss R u ⁻¹' W, curvatureWeight R u (n-k) q ∂μHE[n] := by
  have hm := ((zeta_meas n R).measurable hW).inter (disk_compact n R).measurableSet
  have hp (x : E n) (hx : x ∈ disk n R) : 0 ≤ model R x * area k u x :=
    (mul_pos (model_pos hR x) (area_pos hu k hx)).le
  rw [curvature_integral hu hW,← integral_const_mul,capillaryMeasure,measureReal_def,
    push_integral (f:=fun x => model R x * area k u x) (zeta_meas n R) ((model_cap n R).reg.cont.mul (area_cont hu.reg k)) hp hW,
    ENNReal.toReal_ofReal (setIntegral_nonneg hm (fun x hx => hp _ hx.2))]
  refine setIntegral_congr_fun hm fun x hx => ?_
  rw [curvature,area,areaDensity,mixedHess,mixedHess,md_rev _ _ hk,Nat.choose_symm hk]
  have hw := w_pos x
  have hd := (hu.Hess_posDef hx.2).det_pos
  have hc : 0 < (n.choose k : ℝ) := by exact_mod_cast Nat.choose_pos hk
  field_simp

end CapillaryLp

