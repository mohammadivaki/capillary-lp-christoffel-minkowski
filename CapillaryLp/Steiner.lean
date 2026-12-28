import CapillaryLp.SweepVolume
import CapillaryLp.Mixed

/-! # The capillary local Steiner formula, Lemma 2.6 -/
noncomputable section

open Set Metric Filter Topology
open scoped RealInnerProductSpace ContDiff

namespace CapillaryLp

variable {n : ℕ} {R : ℝ} {u v : E n → ℝ} {x y : E n}

open MeasureTheory Finset

variable {ρ : ℝ} {S : Set (E n)} {g : E n → ℝ}

theorem mixed_integrable (hu : C2 R u) (hv : C2 R v) (hg : ContinuousOn g (disk n R))
    (hs : S ⊆ disk n R) (k : ℕ) :
    IntegrableOn (fun x => g x * mixedHess k u v x) S :=
  ((hg.mul (mixedHess_cont hu hv k)).integrableOn_compact (disk_compact n R)).mono_set hs

theorem integral_det_binomial (hu : C2 R u) (hv : C2 R v) (hg : ContinuousOn g (disk n R))
    (hs : S ⊆ disk n R) (t : ℝ) :
    (∫ x in S, g x * (Hess v x + t • Hess u x).det) =
      ∑ j ∈ range (n+1), (n.choose j : ℝ) * (∫ x in S, g x * mixedHess j u v x) * t^j := by
  let f (j : ℕ) (x : E n) := (n.choose j : ℝ) * (g x * mixedHess j u v x) * t^j
  have he (x : E n) :
      g x * (Hess v x + t • Hess u x).det = ∑ j ∈ range (n+1), f j x := by
    rw [det_binomial,Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by unfold f mixedHess; ring
  simp_rw [he]
  rw [integral_finsetSum (f := f) _ (fun j _ =>
    ((mixed_integrable hu hv hg hs j).const_mul _).mul_const _)]
  exact Finset.sum_congr rfl fun j _ => by unfold f; rw [integral_mul_const,integral_const_mul]

theorem integrate_det (hρ : 0 ≤ ρ) (c : ℝ) (A B : Mat n) :
    (∫ t in Ioc 0 ρ, c * (B + t • A).det) =
      ∑ j ∈ range (n+1), (n.choose j : ℝ) * (c * md j A B) * (ρ^(j+1) / (j+1:ℝ)) := by
  let f (j : ℕ) (t : ℝ) := (n.choose j : ℝ) * (c * md j A B) * t^j
  have he (t : ℝ) : c * (B + t • A).det = ∑ j ∈ range (n+1), f j t := by
    rw [det_binomial,Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by unfold f; ring
  have hi (j : ℕ) : IntegrableOn (f j) (Ioc 0 ρ) :=
    ((show Continuous (f j) by unfold f; fun_prop).continuousOn.integrableOn_compact
      isCompact_Icc).mono_set Ioc_subset_Icc_self
  simp_rw [he]
  rw [integral_finsetSum (f := f) _ fun j _ => hi j]
  exact Finset.sum_congr rfl fun j _ => by unfold f; rw [integral_const_mul,integral_Ioc_pow hρ]

theorem integrate_sweep (hu : C2 R u) (hv : C2 R v) (hs : S ⊆ disk n R) (hρ : 0 ≤ ρ) :
    (∫ x in S, ∫ t in Ioc 0 ρ, v x * (Hess u x + t • Hess v x).det) =
      ∑ j ∈ range (n+1), (n.choose j : ℝ) * (∫ x in S, v x * mixedHess j v u x) *
        (ρ^(j+1) / (j+1:ℝ)) := by
  let f (j : ℕ) (x : E n) := (n.choose j : ℝ) * (v x * mixedHess j v u x) *
    (ρ^(j+1) / (j+1:ℝ))
  have hi (j : ℕ) : IntegrableOn (f j) S :=
    ((mixed_integrable hv hu hv.cont hs j).const_mul _).mul_const _
  simp_rw [integrate_det hρ]
  change (∫ x in S, ∑ j ∈ Finset.range (n+1), f j x) = _
  rw [integral_finsetSum (f := f) _ fun j _ => hi j]
  exact Finset.sum_congr rfl fun j _ => by unfold f; rw [integral_mul_const,integral_const_mul]

/-- Sweeping in the directions of a second positive capillary support. -/
theorem local_steiner_of_pos (hn : 0 < n) (hu : Cap R u) (hv : Cap R v)
    (hp : ∀ x ∈ disk n R, 0 < v x) (hs : S ⊆ disk n R)
    (hm : MeasurableSet S) (hρ : 0 < ρ) :
    volume.real (sweep u v '' (S ×ˢ Ioo 0 ρ)) =
      ∑ j ∈ range (n+1), (n.choose j : ℝ) * (∫ x in S, v x * mixedHess j v u x) *
        (ρ^(j+1) / (j+1:ℝ)) := by
  rw [sweep_volume_set hn hu.reg hv.reg hp (fun _ ht => hu.add (hv.smul ht)) hs hm
      Ioo_subset_Ioc_self measurableSet_Ioo,← integrate_sweep hu.reg hv.reg hs hρ.le]
  exact setIntegral_congr_fun hm fun _ _ => setIntegral_congr_set Ioo_ae_eq_Ioc

/-- Elementary symmetric polynomial in the eigenvalues of the shape operator. -/
def curvature (k : ℕ) (u : E n → ℝ) (x : E n) : ℝ :=
  (n.choose k : ℝ) * mixedHess k w u x / (Hess u x).det

def areaDensity (u : E n → ℝ) (x : E n) := w x * (Hess u x).det

theorem local_steiner (hn : 0 < n) (hR : 0 < R) (hu : Cap R u) (hs : S ⊆ disk n R)
    (hm : MeasurableSet S) (hρ : 0 < ρ) :
    volume.real (sweep u (model R) '' (S ×ˢ Ioo 0 ρ)) =
      ∑ j ∈ range (n+1), ρ^(j+1) / (j+1:ℝ) *
        ∫ x in S, model R x / w x * curvature j u x * areaDensity u x := by
  rw [local_steiner_of_pos hn hu (model_cap n R) (fun x _ => model_pos hR x) hs hm hρ]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [mul_comm _ (ρ ^ _ / _),← integral_const_mul]
  congr 1
  refine setIntegral_congr_fun hm fun x hx => ?_
  have hp := (hu.Hess_posDef (hs hx)).det_pos
  have hw := w_pos x
  unfold curvature areaDensity mixedHess
  rw [Hess_model]
  field_simp


end CapillaryLp

