import CapillaryLp.DerivativeBounds

/-! # Differentiation along a vector field that preserves the Robin condition -/
noncomputable section

open Set Metric Filter Topology TauCeti
open scoped NNReal RealInnerProductSpace ContDiff

namespace CapillaryLp.DiskSpace

variable {n : ℕ} {R : ℝ} {α β : ℝ≥0} {x y : E n}

open Matrix
open scoped Matrix.Norms.Elementwise

variable {ι : Type} {A : ι → E n → DualMat n} {U : ι → E n → ℝ} {M K : ℝ≥0}
variable {V : E n → E n} {u : E n → ℝ} {a b : E n} {d : Orders n}

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] {f : E n → X}

theorem D_field (hf : ContDiffAt ℝ 2 f x) (hV : DifferentiableAt ℝ V x) (b : E n) :
    fderiv ℝ (fun y => fderiv ℝ f y (V y)) x b =
      fderiv ℝ f x (fderiv ℝ V x b) + D2V f x b (V x) := by
  rw [fderiv_clm_apply (cd2_diffD hf) hV]
  rfl

theorem D_direction (hf : ContDiffAt ℝ 2 f x) (a b : E n) :
    fderiv ℝ (fun y => fderiv ℝ f y a) x b = D2V f x b a := by
  rw [D_field hf (differentiableAt_const a)]
  simp

theorem Tangent.robin (hV : Tangent R V) (hR : 0 < R) (hu : C2 R u) (hr : Robin R u) :
    Robin R (fun x => fderiv ℝ u x (V x)) := by
  intro x hx
  have hm := mem_disk.mpr hx.le
  rw [D_field (hu _ hm) ((hV.reg _ hm).differentiableAt (by simp)),hV.radial _ hx]
  change _ + D2 u x x (V x) = _
  rw [hu.symm hm,robin_cross hR (hu _ hm) hr hx (hV.tangent _ hx),add_zero]

theorem D2_field (hu : ContDiffAt ℝ 3 u x) (hV : ContDiffAt ℝ 2 V x) (a b : E n) :
    D2 (fun y => fderiv ℝ u y (V y)) x a b =
      D3 u x (V x) a b + (D2 u x a (fderiv ℝ V x b) + D2 u x b (fderiv ℝ V x a) +
        fderiv ℝ u x (D2V V x a b)) := by
  have he : (fun y => fderiv ℝ (fun z => fderiv ℝ u z (V z)) y b) =ᶠ[𝓝 x]
      fun y => fderiv ℝ u y (fderiv ℝ V y b) + fderiv ℝ (fderiv ℝ u) y b (V y) := by
    filter_upwards [hu.eventually (by simp),hV.eventually (by simp)] with y hy hy'
    exact D_field (cd3_to2 hy) (hy'.differentiableAt (by simp)) b
  have h₂ := cd3_to2 hu
  have hd := cd2_diffD h₂
  have hc : ContDiffAt ℝ 2 (fun y => fderiv ℝ u y (V y)) x :=
    (hu.fderiv_right (m:=2) (by norm_num)).clm_apply hV
  have hG := (cd2_diffD hV).clm_apply (differentiableAt_const (𝕜:=ℝ) (x:=x) b)
  have hF := (cd2_diffD (hu.fderiv_right (m:=2) (by norm_num))).clm_apply
    (differentiableAt_const (𝕜:=ℝ) (x:=x) b)
  have hv := hV.differentiableAt (by simp)
  have eq := congrArg (fun T : Form n => T a) (he.fderiv_eq (𝕜:=ℝ))
  rw [D_direction hc,fderiv_fun_add (hd.clm_apply hG) (hF.clm_apply hv),
    fderiv_clm_apply hd hG,fderiv_clm_apply hF hv] at eq
  simp [D2V,fderiv_clm_apply (cd2_diffD hV) (differentiableAt_const b),
    fderiv_clm_apply (cd2_diffD (hu.fderiv_right (m:=2) (by norm_num))) (differentiableAt_const b)] at eq
  rw [D3_left hu (V x),D3_right hu a (V x) b]
  simp only [D2,D3,D2V]
  linarith only [eq]

end CapillaryLp.DiskSpace

