import CapillaryLp.ParameterIntegral
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts

/-! # Integration by parts with a compactly supported weight -/
noncomputable section

open Set Metric Filter Topology TauCeti
open scoped NNReal RealInnerProductSpace ContDiff

namespace CapillaryLp.DiskSpace

variable {ι : Type} {n : ℕ} {R : ℝ} {α : ℝ≥0} {x y : E n}
    {X Y Z : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {f f' : E n → X} {g : E n → Y} {D : E n → E n →L[ℝ] X} {m j : ℕ}
    {u v : E n → ℝ} {a b : E n}

open MeasureTheory

variable {s : Set (E n)} {F : E n × E n → X} {G : E n × E n → E n}

variable {η : E n → ℝ} {V : E n → E n}

theorem compact_parts (hs : IsCompact s) (hη : ContDiff ℝ 1 η) (ht : tsupport η ⊆ s)
    (hu : ContDiff ℝ 1 u) (b : E n) :
    (∫ y in s, η y * fderiv ℝ u y b) = - ∫ y in s, fderiv ℝ η y b * u y := by
  have he (y) (hy : y ∉ s) : η y = 0 := image_eq_zero_of_notMem_tsupport (mt (@ht y) hy)
  have hd (y) (hy : y ∉ s) : fderiv ℝ η y b = 0 := by
    have hh : y ∉ tsupport (fderiv ℝ η) := fun h => hy (ht (tsupport_fderiv_subset ℝ h))
    rw [image_eq_zero_of_notMem_tsupport hh]
    rfl
  have hi {g : E n → ℝ} (hg : Continuous g) (hz : ∀ y ∉ s, g y = 0) : Integrable g :=
    (integrableOn_iff_integrable_of_support_subset (s:=s)
      (fun y hy => Classical.byContradiction fun hn => hy (hz y hn))).mp (hg.continuousOn.integrableOn_compact hs)
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun y hy => by rw [he y hy,zero_mul]),
    setIntegral_eq_integral_of_forall_compl_eq_zero (fun y hy => by rw [hd y hy,zero_mul])]
  exact integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
    (hi (((hη.continuous_fderiv one_ne_zero).clm_apply continuous_const).mul hu.continuous)
      (fun y hy => by rw [hd y hy,zero_mul]))
    (hi (hη.continuous.mul ((hu.continuous_fderiv one_ne_zero).clm_apply continuous_const))
      (fun y hy => by rw [he y hy,zero_mul]))
    (hi (hη.continuous.mul hu.continuous) (fun y hy => by rw [he y hy,zero_mul]))
    (fun _ _ => hη.differentiable one_ne_zero _) (fun _ _ => hu.differentiable one_ne_zero _)

def component (η : E n → ℝ) (V : E n → E n) (j : Fin n) (y : E n) :=
  η y * ⟪e j,V y⟫

theorem component_cd {l : WithTop ℕ∞} (hη : ContDiff ℝ l η) (hV : ContDiff ℝ l V) (j : Fin n) :
    ContDiff ℝ l (component η V j) := hη.mul (contDiff_const.inner ℝ hV)

theorem expand_form (η : E n → ℝ) (V : E n → E n) (L : Form n) (y : E n) :
    η y * L (V y) = ∑ j : Fin n, component η V j y * L (e j) := by
  have he : ∑ j : Fin n, ⟪e j,V y⟫ • e j = V y := by
    simpa only [OrthonormalBasis.repr_apply_apply,EuclideanSpace.basisFun_apply,e] using
      (EuclideanSpace.basisFun (Fin n) ℝ).sum_repr (V y)
  calc
    _ = η y * L (∑ j : Fin n, ⟪e j,V y⟫ • e j) := by rw [he]
    _ = _ := by simp [map_sum,Finset.mul_sum,component,mul_assoc]

theorem field_parts (hs : IsCompact s) (hη : ContDiff ℝ 1 η) (ht : tsupport η ⊆ s)
    (hu : ContDiff ℝ 1 u) (hV : ContDiff ℝ 1 V) :
    (∫ y in s, η y * fderiv ℝ u y (V y)) =
      - ∑ j : Fin n, ∫ y in s, fderiv ℝ (component η V j) y (e j) * u y := by
  have hi (j : Fin n) : IntegrableOn (fun y => component η V j y * fderiv ℝ u y (e j)) s :=
    ((component_cd hη hV j).continuous.mul
      ((hu.continuous_fderiv one_ne_zero).clm_apply continuous_const)).continuousOn.integrableOn_compact hs
  simp_rw [expand_form η V]
  rw [integral_finsetSum _ (fun j _ => hi j),← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun j _ =>
    compact_parts hs (component_cd hη hV j) (tsupport_mul_subset_left.trans ht) hu _


end CapillaryLp.DiskSpace

