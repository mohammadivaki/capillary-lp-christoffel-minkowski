import CapillaryLp.SurfaceJacobian
import CapillaryLp.RimMeasure
import TauCeti.MeasureTheory.Function.AreaFormula.Integral

/-! # Area and the capillary Gauss map -/
noncomputable section

open Set Metric Filter Topology
open scoped RealInnerProductSpace ContDiff

namespace CapillaryLp

variable {n : ℕ} {R : ℝ} {u v : E n → ℝ} {x y : E n}

open MeasureTheory Steiner
open scoped ENNReal

variable {K : Solid (n+1)} {z p : Space n} {S : Set (E n)} {k j : ℕ} {r : ℝ}

variable {f g : E n → ℝ} {e : E n → E (n+1)} {W : Set (E (n+1))}

def sheet (R : ℝ) (u : E n → ℝ) := position u '' disk n R
def rim (R : ℝ) (u : E n → ℝ) := position u '' sphere 0 R
def normalIndex (R : ℝ) (u : E n → ℝ) := Function.invFunOn (position u) (disk n R)
def outerNormal (R : ℝ) (u : E n → ℝ) (q : E (n+1)) := direction (normalIndex R u q)
def capGauss (R : ℝ) (u : E n → ℝ) (q : E (n+1)) := zeta R (normalIndex R u q)
def curvatureWeight (R : ℝ) (u : E n → ℝ) (j : ℕ) (q : E (n+1)) :=
  (1 - ⟪ambient n (pole n R),outerNormal R u q⟫) * curvature j u (normalIndex R u q)

theorem normalIndex_position (hu : Cap R u) (hx : x ∈ disk n R) :
    normalIndex R u (position u x) = x := hu.position_inj.leftInvOn_invFunOn hx

theorem capGauss_position (hu : Cap R u) (hx : x ∈ disk n R) :
    capGauss R u (position u x) = zeta R x := by rw [capGauss,normalIndex_position hu hx]

theorem capGauss_translation (R : ℝ) (u : E n → ℝ) (q : E (n+1)) :
    capGauss R u q = outerNormal R u q - ambient n (pole n R) := rfl

theorem capGauss_bijective (hu : Cap R u) :
    BijOn (capGauss R u) (sheet R u) (translatedCap n R) := by
  refine ⟨?_,?_,?_⟩
  · rintro _ ⟨x,hx,rfl⟩
    exact ⟨x,hx,(capGauss_position hu hx).symm⟩
  · rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩ he
    rw [capGauss_position hu hx,capGauss_position hu hy] at he
    exact congrArg _ ((zeta_meas n R).injective he)
  · rintro _ ⟨x,hx,rfl⟩
    exact ⟨_,⟨x,hx,rfl⟩,capGauss_position hu hx⟩

theorem sheet_over (hu : Cap R u) (W : Set (E (n+1))) :
    sheet R u ∩ capGauss R u ⁻¹' W = position u '' (zeta R ⁻¹' W ∩ disk n R) := by
  ext q
  constructor
  · rintro ⟨⟨x,hx,rfl⟩,hw⟩
    rw [mem_preimage,capGauss_position hu hx] at hw
    exact ⟨x,⟨hw,hx⟩,rfl⟩
  · rintro ⟨x,⟨hw,hx⟩,rfl⟩
    exact ⟨⟨_,hx,rfl⟩,by rw [mem_preimage,capGauss_position hu hx]; exact hw⟩

theorem Cap.area_integral (hu : Cap R u) (hs : S ⊆ disk n R) (hm : MeasurableSet S)
    (F : E (n+1) → ℝ) :
    (∫ q in position u '' S, F q ∂μHE[n]) = ∫ x in S, areaDensity u x * F (position u x) := by
  have he := TauCeti.integral_image_eq_integral_normDet_fderiv_smul hm
    (fun x hx => position_diff (hu.reg x (hs hx))) (fun _ hx => hu.position_immersion (hs hx))
    (hu.position_inj.mono hs) F
  rw [finrank_euclideanSpace_fin] at he
  refine he.trans (setIntegral_congr_fun hm fun x hx => ?_)
  rw [hu.surface_jacobian (hs hx),smul_eq_mul]

theorem Cap.rim_null (hu : Cap R u) (hn : 0 < n) :
    μHE[n] (rim R u) = 0 := by
  have he := lintegral_normDet_fderiv_eq_euclideanHausdorffMeasure_image
    (isClosed_sphere (x:=(0:E n)) (ε:=R)).measurableSet
    (fun x hx => position_diff (hu.reg x (sphere_subset_closedBall hx)))
    (fun _ hx => hu.position_immersion (sphere_subset_closedBall hx))
    (hu.position_inj.mono sphere_subset_closedBall)
  rw [finrank_euclideanSpace_fin,Measure.restrict_eq_zero.mpr (sphere_null hn R),
    lintegral_zero_measure] at he
  exact he.symm

theorem curvature_integral (hu : Cap R u) (hW : MeasurableSet W) (j : ℕ) :
    (∫ q in sheet R u ∩ capGauss R u ⁻¹' W, curvatureWeight R u j q ∂μHE[n]) =
      ∫ x in zeta R ⁻¹' W ∩ disk n R, model R x / w x * curvature j u x * areaDensity u x := by
  have hm := ((zeta_meas n R).measurable hW).inter
    (disk_compact n R).measurableSet
  rw [sheet_over hu,hu.area_integral inter_subset_right hm]
  refine setIntegral_congr_fun hm fun x hx => ?_
  have he := capWeight_zeta R x
  rw [capWeight,shiftUp_zeta] at he
  rw [curvatureWeight,outerNormal,normalIndex_position hu hx.2,he,ell,support,mul_comm]

end CapillaryLp

