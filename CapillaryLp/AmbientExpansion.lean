import CapillaryLp.Marginal

/-! # The polynomial of a body contained in a proper subspace -/
noncomputable section

open Set Metric Filter Topology MeasureTheory Module
open scoped ENNReal NNReal RealInnerProductSpace Pointwise

namespace CapillaryLp.Steiner

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {K P : ConvexBody V} {x y u v : V} {r s : ℝ} {d j k l : ℕ} {F W : Set V}

variable {L : Submodule ℝ V} {H : ConvexBody L} {ξ : L} {η : Lᗮ} {β : ℝ} {e m : ℕ}
variable [MeasurableSpace V] [BorelSpace V] {f : V → ℝ≥0∞}


theorem tube_lift (H : ConvexBody L) (h : finrank ℝ Lᗮ = e+1) (hr : 0 < r)
    (hW : MeasurableSet W) :
    tube (ambient H) r W = coeff e r * (volume (H : Set L) * surface Lᗮ W) +
      ∑ j ∈ Finset.range (finrank ℝ L),
        coeff (j+e+1) r * lifting L j e (term H j) W := by
  let f := (sector r W).indicator (1 : V → ℝ≥0∞)
  have hf : Measurable f := measurable_const.indicator (sector_meas r hW)
  have he : tube (ambient H) r W = ∫⁻ x, f (gap (ambient H) x) := by
    rw [tube_apply _ _ hW,← setLIntegral_one,← lintegral_indicator
      ((gap_cont _).measurable (sector_meas _ hW))]
    exact lintegral_congr fun x => by
      by_cases hx : gap (ambient H) x ∈ sector r W
      · rw [indicator_of_mem (show x ∈ gap (ambient H) ⁻¹' sector r W from hx)]
        exact (indicator_of_mem hx (1 : V → ℝ≥0∞)).symm
      rw [indicator_of_notMem (show x ∉ gap (ambient H) ⁻¹' sector r W from hx)]
      exact (indicator_of_notMem hx (1 : V → ℝ≥0∞)).symm
  rw [he,ambient_integral H hf,gap_integral H (marginal_meas _ hf)]
  congr 1
  · unfold f
    rw [marginal_zero _ hr hW,h,Nat.add_sub_cancel,mul_left_comm]
  exact Finset.sum_congr rfl fun j hj => marginal_sum H h hr hW (Finset.mem_range.mp hj)

def embedded (H : ConvexBody L) (e l : ℕ) : Measure V :=
  if l < e then 0 else
    if l = e then volume (H : Set L) • surface Lᗮ
    else lifting L (l-e-1) e (term H (l-e-1))

@[simp] theorem embedded_top (H : ConvexBody L) (e : ℕ) :
    embedded H e e = volume (H : Set L) • surface Lᗮ := by simp [embedded]

theorem embedded_lower (H : ConvexBody L) (j e : ℕ) :
    embedded H e (e+1+j) = lifting L j e (term H j) := by
  rw [embedded,ite_eq_right (by omega),ite_eq_right (by omega),show e+1+j-e-1 = j by omega]

theorem ambient_expansion (H : ConvexBody L) (h : finrank ℝ Lᗮ = e+1) :
    Expansion (ambient H) (embedded H e) := by
  intro r hr
  ext W hw
  have hd : finrank ℝ V = e+1+finrank ℝ L := by
    have := L.finrank_add_finrank_orthogonal
    omega
  rw [tube_lift H h hr hw,hd,Finset.sum_range_add,Finset.sum_range_succ]
  have hz : (∑ l ∈ Finset.range e, coeff l r • embedded H e l) = 0 := by
    apply Finset.sum_eq_zero
    intro l hl
    rw [embedded,ite_eq_left (Finset.mem_range.mp hl),smul_zero]
  rw [hz,zero_add,add_apply,embedded_top,smul_apply,smul_apply,smul_eq_mul,smul_eq_mul,
    sum_apply]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [embedded_lower,smul_apply,smul_eq_mul,show j + e + 1 = e + 1 + j by omega]

theorem ambient_term (H : ConvexBody L) (h : finrank ℝ Lᗮ = e+1) (hl : l < finrank ℝ V) :
    term (ambient H) l = embedded H e l :=
  (expansion (ambient H)).unique (ambient_expansion H h) hl

end CapillaryLp.Steiner
