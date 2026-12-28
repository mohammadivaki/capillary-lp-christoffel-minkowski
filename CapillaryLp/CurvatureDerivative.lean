import CapillaryLp.Nonlinear
import CapillaryLp.BaseExistence
import CapillaryLp.ZeroKernel

/-! # The derivative with respect to the support function -/
noncomputable section

open Set Metric Filter Topology TauCeti
open scoped NNReal RealInnerProductSpace ContDiff

namespace CapillaryLp.DiskSpace

variable {n : ℕ} {R : ℝ} {α β : ℝ≥0} {x y : E n}

open Matrix
open scoped Matrix.Norms.Elementwise

variable {k : ℕ} {a : ℝ} {w₀ u v : Solution n R α} {z : Argument n R α}

def derivative (k : ℕ) (z : Argument n R α) : Lin n R α :=
  fderiv ℝ (curvature k) z ∘L ContinuousLinearMap.inr ℝ _ _

def variation (k : ℕ) (z : Argument n R α) (v : Solution n R α) (x : E n) :=
  lift z.2 x ^ (-z.1.1) * ((k:ℝ) * mixedVariation k (lift z.2) (lift z.1.2) (lift v) x -
    z.1.1 * (mixedHess k (lift z.2) (lift z.1.2) x / lift z.2 x) * lift v x)

theorem derivative_cont (k : ℕ) (h : Pos z.2) :
    ContinuousAt (derivative (n:=n) (R:=R) (α:=α) k) z :=
  ((curvature_cd k h).continuousAt_fderiv (by simp)).clm_comp continuousAt_const

theorem affine_deriv {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] (a b : Y) :
    HasDerivAt (fun t : ℝ => a + t • b) b 0 := by
  simpa only [one_smul] using ((hasDerivAt_id' (0:ℝ)).smul_const b).const_add a

theorem density_deriv (hR : 0 < R) (hk : k ≤ n) (h : Pos z.2)
    (hx : x ∈ disk n R) (v : Solution n R α) :
    HasDerivAt (fun t : ℝ => density k (z.1,z.2 + t • v) x) (variation k z v x) 0 := by
  have hp := h _ hx
  have hf := (affine_deriv (lift z.2 x) (lift v x)).rpow_const (p:=-z.1.1)
    (Or.inl (by simpa using hp.ne'))
  have hg := md_hasDeriv hk (affine_deriv (Hess (lift z.2) x) (Hess (lift v) x))
    (hasDerivAt_const (0:ℝ) (Hess (lift z.1.2) x))
  have he (t : ℝ) : Hess (lift z.2 + t • lift v) x =
      Hess (lift z.2) x + t • Hess (lift v) x := by
    have hc := lift_c2 hR v _ hx
    rw [Hess_add (lift_c2 hR z.2 _ hx) (show ContDiffAt ℝ 2 (t • lift v) x from
      contDiffAt_const.smul hc),Hess_smul hc]
  simp only [density,mixedHess,map_add,map_smul,he,Pi.add_apply,Pi.smul_apply]
  apply (hf.fun_mul hg).congr_deriv
  simp only [zero_smul,add_zero,map_zero,mul_zero,variation,mixedVariation,mixedHess,
    Real.rpow_sub_one hp.ne']
  ring

def evalT (p : disk n R) : Target n R α →L[ℝ] ℝ :=
  HolderSpace.evalCLM p ∘L (target n R α).subtypeL

@[simp] theorem evalT_apply (p : disk n R) (f : Target n R α) : evalT p f = f.val p := rfl

theorem derivative_apply (hR : 0 < R) (hk : k ≤ n) (h : Pos z.2)
    (v : Solution n R α) (p : disk n R) : (derivative k z v).val p = variation k z v p := by
  let g (t : ℝ) := z + t • ((0,v) : Argument n R α)
  have he : g 0 = z := by simp [g]
  have hg : HasDerivAt g (0,v) 0 := affine_deriv _ _
  have hd : HasFDerivAt (curvature k) (fderiv ℝ (curvature k) z) (g 0) := by
    rw [he]
    exact ((curvature_cd k h).differentiableAt (by simp)).hasFDerivAt
  have ht := (evalT p).hasFDerivAt.comp_hasDerivAt 0 (hd.comp_hasDerivAt 0 hg)
  refine ht.unique ((density_deriv hR hk h p.2 v).congr_of_eventuallyEq ?_)
  have hc : Tendsto g (𝓝 0) (𝓝 z) := he ▸ hg.continuousAt
  filter_upwards [hc.eventually (curvature_near hR k h)] with t ht
  simp only [Function.comp_apply,evalT_apply,ht]
  have hz : g t = (z.1,z.2 + t • v) := Prod.ext (by simp [g]) rfl
  rw [hz]

theorem derivative_raw (hR : 0 < R) (hk : k ≤ n) (h : Pos z.2)
    (v : Solution n R α) (hx : x ∈ disk n R) :
    raw (derivative k z v).val x = variation k z v x := by
  rw [raw_apply _ hx,derivative_apply hR hk h]

theorem derivative_injective (hR : 0 < R) (hk : 1 ≤ k) (hkn : k < n)
    (hu : Cap R (lift z.2)) (hp : Pos z.2) (hw : Cap R (lift z.1.2)) (hq : Pos z.1.2)
    (ha : 0 ≤ z.1.1) (ha' : z.1.1 < k) : Function.Injective (derivative k z) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro v hv
  apply solution_ext hR
  rw [map_zero]
  refine linear_kernel hR hk hkn hu hp hw hq (lift_c2 hR v) (lift_robin hR v)
    (lift_even v) ha ha' ?_
  intro x hx
  have he := (derivative_raw hR hkn.le hp v hx).symm
  rw [hv,Submodule.coe_zero,raw_zero,Pi.zero_apply,variation] at he
  exact (mul_eq_zero.mp he).resolve_left (Real.rpow_pos_of_pos (hp _ hx) _).ne'

end CapillaryLp.DiskSpace

