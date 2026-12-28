import CapillaryLp.Jacobian
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! # Local volume in affine coordinates of the normal -/
noncomputable section

open Set Metric Filter Topology
open scoped RealInnerProductSpace ContDiff

namespace CapillaryLp

variable {n : ℕ} {R : ℝ} {u v : E n → ℝ} {x y : E n}

open MeasureTheory

variable {ρ : ℝ} {S : Set (E n)}

def density (u v : E n → ℝ) (p : Space n) : ℝ :=
  v p.1 * (Hess u p.1 + p.2 • Hess v p.1).det

theorem density_cont (hu : C2 R u) (hv : C2 R v) (I : Set ℝ) :
    ContinuousOn (density u v) (disk n R ×ˢ I) := by
  have hf : MapsTo (Prod.fst : Space n → E n) (disk n R ×ˢ I) (disk n R) :=
    fun _ h => h.1
  exact (hv.cont.comp continuousOn_fst hf).mul
    (continuous_id.matrix_det.comp_continuousOn ((hu.Hess_cont.comp continuousOn_fst hf).add
      (continuousOn_snd.smul (hv.Hess_cont.comp continuousOn_fst hf))))

theorem density_integrable (hu : C2 R u) (hv : C2 R v) (hs : S ⊆ disk n R) (ρ : ℝ) :
    IntegrableOn (density u v) (S ×ˢ Ioc 0 ρ) volume :=
  ((density_cont hu hv (Icc 0 ρ)).integrableOn_compact
    ((disk_compact n R).prod isCompact_Icc)).mono_set (Set.prod_mono hs Ioc_subset_Icc_self)

theorem sweep_volume_set (hn : 0 < n) (hu : C2 R u) (hv : C2 R v)
    (hp : ∀ x ∈ disk n R, 0 < v x) (hc : ∀ t : ℝ, 0 < t → Cap R (u + t • v))
    (hs : S ⊆ disk n R) (hm : MeasurableSet S) {I : Set ℝ}
    (hI : I ⊆ Ioc 0 ρ) (hIm : MeasurableSet I) :
    volume.real (sweep u v '' (S ×ˢ I)) =
      ∫ x in S, ∫ t in I, v x * (Hess u x + t • Hess v x).det := by
  have hJ := integral_image_eq_integral_abs_det_fderiv_smul (volume.prod volume)
    (f := sweep u v) (f' := fderiv ℝ (sweep u v))
    (hm.prod hIm)
    (fun p h => (sweep_hasDeriv (hu _ (hs h.1)) (hv _ (hs h.1))).hasFDerivWithinAt)
    ((sweep_inj hn hu hv hp hc).mono (Set.prod_mono hs (hI.trans Ioc_subset_Ioi_self))) (fun _ => (1:ℝ))
  rw [setIntegral_const,smul_eq_mul,mul_one] at hJ
  refine hJ.trans ?_
  refine Eq.trans ?_ (setIntegral_prod (density u v) (μ := volume) (ν := volume)
    (s := S) (t := I) ((density_integrable hu hv hs ρ).mono_set (Set.prod_mono (Subset.refl _) hI)))
  refine setIntegral_congr_fun (hm.prod hIm) ?_
  intro p h
  have hx := hs h.1
  have hpos := (hc p.2 (hI h.2).1).Hess_posDef hx
  have ht : ContDiffAt ℝ 2 (p.2 • v) p.1 := contDiffAt_const.smul (hv _ hx)
  rw [Hess_add (hu _ hx) ht,Hess_smul (hv _ hx)] at hpos
  change |(fderiv ℝ (sweep u v) p).det| • (1:ℝ) = _
  rw [sweep_det (hu _ hx) (hv _ hx),abs_of_pos (mul_pos (hp _ hx) hpos.det_pos),
    smul_eq_mul,mul_one]
  rfl

theorem sweep_volume (hn : 0 < n) (hu : C2 R u) (hv : C2 R v)
    (hp : ∀ x ∈ disk n R, 0 < v x) (hc : ∀ t : ℝ, 0 < t → Cap R (u + t • v))
    (hs : S ⊆ disk n R) (hm : MeasurableSet S) (ρ : ℝ) :
    volume.real (sweep u v '' (S ×ˢ Ioc 0 ρ)) =
      ∫ x in S, ∫ t in Ioc 0 ρ, v x * (Hess u x + t • Hess v x).det :=
  sweep_volume_set hn hu hv hp hc hs hm (Subset.refl _) measurableSet_Ioc

theorem sweep_volume_diff (hn : 0 < n) (hR : 0 < R) (hu : C2 R u) (hv : C2 R v)
    (hp : ∀ x ∈ disk n R, 0 < v x) (hc : ∀ t : ℝ, 0 < t → Cap R (u + t • v))
    (hρ : 0 < ρ) :
    volume.real (body R (u + ρ • v)) - volume.real (body R u) =
      ∫ x in disk n R, ∫ t in Ioc 0 ρ, v x * (Hess u x + t • Hess v x).det := by
  have h := sweep_volume hn hu hv hp hc (S := disk n R) (Subset.refl _)
    (disk_compact n R).measurableSet ρ
  have hsub : body R u ⊆ body R (u + ρ • v) :=
    body_mono fun x hx => le_add_of_nonneg_right (mul_pos hρ (hp x hx)).le
  rw [sweep_image hn hR hu hv hp hc, measureReal_sdiff hsub (body_closed R u).measurableSet
    ((hc ρ hρ).compact hR).measure_lt_top.ne] at h
  exact h

theorem integral_Ioc_pow {r : ℝ} (hr : 0 ≤ r) (j : ℕ) :
    (∫ t in Ioc 0 r, t ^ j) = r ^ (j+1) / (j+1 : ℝ) := by
  rw [← intervalIntegral.integral_of_le hr,integral_pow,zero_pow (by omega : j+1 ≠ 0),sub_zero]

theorem volume_body (hn : 0 < n) (hR : 0 < R) (hu : Cap R u)
    (hp : ∀ x ∈ disk n R, 0 < u x) :
    volume.real (body R u) = (∫ x in disk n R, u x * (Hess u x).det) / (n+1 : ℝ) := by
  have h0 : C2 R (0 : E n → ℝ) := fun _ _ => contDiffAt_const
  have h := sweep_volume_diff hn hR h0 hu.reg hp
    (fun t ht => by rw [zero_add]; exact hu.smul ht) zero_lt_one
  have hz (x : E n) : Hess 0 x = 0 := by ext; simp [Hess]
  have he : volume.real ({0} : Set (Space n)) = 0 := by
    change ((volume.prod volume : Measure (Space n)) {(0,0)}).toReal = 0
    rw [← Set.singleton_prod_singleton,Measure.prod_prod]
    simp
  rw [one_smul,zero_add,body_zero _ hR,he,sub_zero] at h
  rw [h, ← integral_div]
  refine setIntegral_congr_fun (disk_compact n R).measurableSet ?_
  intro x _
  simp only [hz,zero_add,Matrix.det_smul,Fintype.card_fin,integral_const_mul,
    integral_mul_const,integral_Ioc_pow zero_le_one,one_pow]
  ring

end CapillaryLp

