import CapillaryLp.Restriction

/-! # The matrix inequality at a positive lower test -/
noncomputable section

open Set Metric Filter Topology
open scoped RealInnerProductSpace ContDiff

namespace CapillaryLp

variable {n : ℕ} {R : ℝ} {u v : E n → ℝ} {x y : E n}

open Matrix
open scoped Matrix.Norms.Elementwise


variable {k : ℕ} {a b : E n} {d q θ : ℝ} {φ f s ψ : E n → ℝ}

theorem LowerTest.schur (h : LowerTest u ψ x a) (hu : ContDiffAt ℝ 4 u x)
    (hk : 1 ≤ k) (hkn : k ≤ n) :
    DD (operator k) (x,Hess u x) (0,restricted u ψ x a) (0,restricted u ψ x a) ≤
      lin k x (Hess u x) (Hess (fun z => D2 u z a a) x) -
        lin k x (Hess u x) (Hess (ψ * directionForm a) x) := by
  have hc := cd4_to3 hu
  have hc' := cd3_to2 hc
  have hh := h.hess_pos hc'
  have hy := restricted_symm hc ψ a
  have hp := scaledSigma_pos hkn hh x
  have hj : DD (operator k) (x,Hess u x) (0,restricted u ψ x a) (0,restricted u ψ x a) =
      DD (recipSigma k x) (Hess u x) (restricted u ψ x a) (restricted u ψ x a) :=
    (joint_right (recipSigma_cd hp) _).2
  rw [hj,← map_sub]
  have hψ : ContDiffAt ℝ 2 (ψ * directionForm a) x := h.smooth.mul (directionForm_cd x a)
  have hc'' := (isHermitian_hessianMatrix (cd4_pair hu a a)).sub
    (isHermitian_hessianMatrix hψ)
  refine (inverse_concavity hk hkn hh hy x).trans
    (lin_schur (g := gradientPart x a (gradient ψ x)) hk hkn hh hy hc''
      (h.principal hc') (h.restricted_null hc) ?_)
  intro b c
  rw [form_sub,form_Hess (cd4_pair hu a a),form_Hess hψ,form_Hess hc',
    restricted_form hc,pair_D2 hu]
  have hwn : 0 ≤ D2 w x c c := by
    rw [← form_Hess (w_cd2 x)]
    exact form_nn (Hess_w_pos x).posSemidef c
  linarith only [h.variation hu b c,mul_nonneg h.pos.le hwn]

def rankError (k : ℕ) (u ψ : E n → ℝ) (x a : E n) :=
  DD (operator k) (x,Hess u x) (a,fderiv ℝ (Hess u) x a) (a,fderiv ℝ (Hess u) x a) -
    DD (operator k) (x,Hess u x) (0,restricted u ψ x a) (0,restricted u ψ x a)

theorem RankEquation.test_ineq (h : RankEquation R k d f u) (hx : ‖x‖ < R)
    (ht : LowerTest u ψ x a) :
    lin k x (Hess u x) (Hess (ψ * directionForm a) x) ≤
      rankError k u ψ x a + powerRatio d f u x * d / u x * (ψ x * D2 w x a a) := by
  have hm := mem_disk.mpr hx.le
  have h1 := ht.schur (h.reg _ hm) h.degree h.dim.le
  have h2 := h.rhs_lower hm a
  rw [ht.contact,h.second hx] at h2
  unfold rankError
  linarith only [h1,h2]

end CapillaryLp

