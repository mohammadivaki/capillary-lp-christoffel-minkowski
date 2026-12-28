import CapillaryLp.OrdinarySweep

/-! # Classical local parallel volume in normal coordinates -/
noncomputable section

open Set Metric Filter Topology
open scoped RealInnerProductSpace ContDiff

namespace CapillaryLp

variable {n : ℕ} {R : ℝ} {u v : E n → ℝ} {x y : E n}

open MeasureTheory Steiner
open scoped ENNReal

variable {K : Solid (n+1)} {z p : Space n} {S : Set (E n)} {k j : ℕ} {r : ℝ}

variable (h : Patch K R u) (hu : C2 R u)
  (hp : ∀ x ∈ disk n R, (Hess u x).PosSemidef)
  (hs : S ⊆ disk n R) (hm : MeasurableSet S)

include h hu hp hs hm in
theorem Patch.tube_integral (r : ℝ) :
    (tube K r).real (direction '' S) =
      ∫ x in S, ∫ t in Ioc 0 r, w x * (Hess u x + t • Hess w x).det := by
  have hw := w_reg n R
  rw [measureReal_def,h.sweep_measure hs hm]
  have hJ := integral_image_eq_integral_abs_det_fderiv_smul (volume.prod volume)
    (f := sweep u w) (f' := fderiv ℝ (sweep u w))
    (hm.prod (measurableSet_Ioo (a:=(0:ℝ)) (b:=r)))
    (fun p h' => (sweep_hasDeriv (hu _ (hs h'.1)) (hw _ (hs h'.1))).hasFDerivWithinAt)
    (h.sweep_injective.mono (Set.prod_mono hs Ioo_subset_Ioi_self)) (fun _ => (1:ℝ))
  rw [setIntegral_const,smul_eq_mul,mul_one] at hJ
  refine hJ.trans ?_
  refine Eq.trans ?_ (Eq.trans (setIntegral_prod (density u w) (μ:=volume) (ν:=volume)
    (s:=S) (t:=Ioo 0 r) ((density_integrable hu hw hs r).mono_set
      (Set.prod_mono (Subset.refl _) Ioo_subset_Ioc_self))) ?_)
  · refine setIntegral_congr_fun (hm.prod measurableSet_Ioo) ?_
    intro p h'
    have hx := hs h'.1
    have hpos := Matrix.PosDef.posSemidef_add (hp _ hx) ((Hess_w_pos p.1).smul h'.2.1)
    change |(fderiv ℝ (sweep u w) p).det| • (1:ℝ) = _
    rw [sweep_det (hu _ hx) (hw _ hx),abs_of_pos (mul_pos (w_pos _) hpos.det_pos),
      smul_eq_mul,mul_one]
    rfl
  · exact setIntegral_congr_fun hm fun _ _ => setIntegral_congr_set Ioo_ae_eq_Ioc

include h hu hp hs hm in
theorem Patch.coefficient (hj : j ≤ n) :
    (term K j).real (direction '' S) =
      (n.choose j : ℝ) * (∫ x in S, w x * mixedHess j w u x) := by
  have he (r : ℝ) (hr : 0 < r) :
      ∑ i ∈ Finset.range (n+1), (term K i).real (direction '' S) / (i+1:ℝ) * r^i =
      ∑ i ∈ Finset.range (n+1),
        (n.choose i : ℝ) * (∫ x in S, w x * mixedHess i w u x) / (i+1:ℝ) * r^i := by
    have hh := (expansion K).real hr (direction '' S)
    rw [finrank_euclideanSpace_fin, h.tube_integral hu hp hs hm r,
      integrate_sweep hu (w_reg n R) hs hr.le,Finset.sum_div] at hh
    refine hh.symm.trans (Finset.sum_congr rfl fun i _ => ?_)
    rw [pow_succ]
    field_simp
  exact (div_left_inj₀ (show (j+1:ℝ) ≠ 0 by positivity)).mp (coeff_unique he hj)

end CapillaryLp

