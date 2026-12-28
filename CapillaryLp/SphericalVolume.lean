import CapillaryLp.SphericalMixed

/-! # Definition 2.3 and the classical mixed volume of the enclosed bodies -/
noncomputable section

open Set Metric Filter Topology
open scoped RealInnerProductSpace ContDiff

namespace CapillaryLp

variable {n : ℕ} {R : ℝ} {u v : E n → ℝ} {x y : E n}

open MeasureTheory ConvexBody Matrix Function

variable {g f s : E n → ℝ} {k : ℕ} {a b : ℝ} {U : Fin n → E n → ℝ}

theorem translated_integral (n : ℕ) (R : ℝ) (F : E n → ℝ) :
    (∫ q in translatedCap n R, F (coordinates R q) ∂μHE[n]) =
      ∫ x in disk n R, sphericalDensity x * F x := by
  rw [← push_spherical,push,(zeta_meas n R).integral_map,
    integral_withDensity_eq_integral_toReal_smul₀
      ((sphericalDensity_cont n R).aemeasurable measurableSet_closedBall).ennreal_ofReal
      (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  refine setIntegral_congr_fun measurableSet_closedBall fun x _ => ?_
  rw [coordinates_zeta,ENNReal.toReal_ofReal (sphericalDensity_pos _).le,smul_eq_mul]

def capillaryMixedVolume (R : ℝ) (s : E n → ℝ) (U : Fin n → E n → ℝ) :=
  (1 / (n+1 : ℝ)) * ∫ q in translatedCap n R,
    s (coordinates R q) * mixedRadii U (coordinates R q) ∂μHE[n]

theorem mixedVolume_cap (hn : 0 < n) (hR : 0 < R) (hf : Cap R f) (X : Fin n → Caps n R) :
    capillaryMixedVolume R (support f) (fun i => support (X i).val) =
      mixedVolume (Fin.cons (solid R f) (fun i => solid R (X i).val)) := by
  let F (x : E n) := support f x * mixedRadii (fun i => support (X i).val) x
  have he : (∫ x in disk n R, sphericalDensity x * F x) = mixedIntegral f X := by
    refine setIntegral_congr_fun measurableSet_closedBall fun x hx => ?_
    dsimp only [F]
    rw [mixedRadii_support X hx,sphericalDensity,support]
    have hw := w_pos x
    have hd := (Hess_w_pos x).det_pos
    field_simp
  rw [capillaryMixedVolume,translated_integral n R F,he,mixed_integral_general hn hR hf,
    mixedSolid,firstMV,one_div,inv_mul_cancel_left₀ (by positivity : (n+1:ℝ) ≠ 0)]

theorem definition_2_3 (hs : C2 R s) (hk : k ≤ n) (g : E n → ℝ) :
    capillaryMixedVolume R g (copies n k s (ell R)) =
      (1 / (n+1 : ℝ)) * ∫ q in translatedCap n R,
        g (coordinates R q) * (sphericalSigma k s (coordinates R q) / (n.choose k:ℝ)) ∂μHE[n] := by
  unfold capillaryMixedVolume
  refine congrArg (_ * ·) (setIntegral_congr_fun
    ((zeta_meas n R).measurableSet_image' measurableSet_closedBall) ?_)
  rintro _ ⟨x,hx,rfl⟩
  simp only [coordinates_zeta,mixedRadii_copies (hs _ hx) hk]


end CapillaryLp

