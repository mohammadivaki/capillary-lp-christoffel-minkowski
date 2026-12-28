import CapillaryLp.Higher

/-! # Second derivatives under a change of affine coordinates -/
noncomputable section

open Set Metric Filter Topology
open scoped RealInnerProductSpace ContDiff

namespace CapillaryLp

variable {n : ℕ} {R : ℝ} {u v : E n → ℝ} {x y : E n}

variable {ψ : E n → E n}

theorem D2_comp (hu : ContDiffAt ℝ 2 u (ψ x)) (hψ : ContDiffAt ℝ 2 ψ x)
    (a b : E n) :
    D2 (u ∘ ψ) x a b =
    D2 u (ψ x) (fderiv ℝ ψ x a) (fderiv ℝ ψ x b) +
      fderiv ℝ u (ψ x) (D2V ψ x a b) := by
  let L : (E n →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ b
  have he : (fun y => L (fderiv ℝ (u ∘ ψ) y)) =ᶠ[𝓝 x]
      fun y => (fderiv ℝ u ∘ ψ) y (fderiv ℝ ψ y b) := by
    filter_upwards [hψ.eventually (by simp),
      hψ.continuousAt.eventually (hu.eventually (by simp))] with y hp hf
    rw [fderiv_comp _ (cd2_diff hf) (cd2_diff hp)]
    rfl
  have hd := D_linear L (cd2_diffD (hu.comp x hψ)) a
  rw [he.fderiv_eq,fderiv_clm_apply ((cd2_diffD hu).comp x (cd2_diff hψ))
    ((cd2_diffD hψ).clm_apply (differentiableAt_const b)),fderiv_comp _ (cd2_diffD hu) (cd2_diff hψ),
    fderiv_clm_apply (cd2_diffD hψ) (differentiableAt_const b)] at hd
  simp [L,D2,D2V,add_comm] at hd ⊢
  exact hd.symm

theorem D2_transform (hu : ContDiffAt ℝ 2 u (ψ x)) (hψ : ContDiffAt ℝ 2 ψ x)
    (hv : ContDiffAt ℝ 2 v x) (a b : E n) (h1 : D2 v x a b = 0)
    (h2 : D2V (fun z => v z • ψ z) x a b = 0) :
    D2 (fun z => v z * (u ∘ ψ) z) x a b =
      v x * D2 u (ψ x) (fderiv ℝ ψ x a) (fderiv ℝ ψ x b) := by
  rw [D2_mul hv (hu.comp x hψ),h1,D2_comp hu hψ,
    fderiv_comp _ (cd2_diff hu) (cd2_diff hψ)]
  rw [D2V_smul hv hψ,h1,zero_smul,add_zero] at h2
  have he := congrArg (fderiv ℝ u (ψ x)) h2
  simp at he ⊢
  linarith only [he]

theorem D2_affine (L : E n →L[ℝ] ℝ) (c : ℝ) (x : E n) :
    D2 (fun z => c + L z) x = 0 := by
  have he : fderiv ℝ (fun z => c + L z) = fun _ => L :=
    funext fun _ => (L.hasFDerivAt.const_add c).fderiv
  rw [D2,he,fderiv_fun_const]

theorem D2V_affine (L : E n →L[ℝ] E n) (c x : E n) :
    D2V (fun z => c + L z) x = 0 := by
  have he : fderiv ℝ (fun z => c + L z) = fun _ => L :=
    funext fun _ => (L.hasFDerivAt.const_add c).fderiv
  rw [D2V,he,fderiv_fun_const]

theorem D2V_congr {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f g : E n → F} (he : f =ᶠ[𝓝 x] g) : D2V f x = D2V g x :=
  (he.fderiv (𝕜 := ℝ)).fderiv_eq

end CapillaryLp

