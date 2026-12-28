import CapillaryLp.Restriction

/-! # The matrix inequality at a lower test -/
noncomputable section

open Set Metric Filter Topology
open scoped RealInnerProductSpace ContDiff

namespace CapillaryLp

variable {n : ℕ} {R : ℝ} {u v : E n → ℝ} {x y : E n}

open Matrix
open scoped Matrix.Norms.Elementwise


variable {k : ℕ} {a b : E n} {d q θ : ℝ} {φ f s ψ : E n → ℝ}

/-- Regularize the Hessian by ε times the metric in the Schur inequality.
The principal direction is unchanged, including at a zero principal radius. -/
theorem semidefinite_schur {H Y C : Mat n} {g : E n} {t : ℝ} (hk : 1 ≤ k) (hkn : k ≤ n)
    (hh : H.PosSemidef) (hp : 0 < scaledSigma k x H) (hy : Y.IsHermitian) (hc : C.IsHermitian)
    (ha : act H a = t • act (Hess w x) a) (hz : act Y a = 0)
    (h : ∀ v b : E n, 0 ≤ form C v v + 4 * (form Y v b +
      ⟪act (Hess w x) a,v⟫ * ⟪g,b⟫) + 2 * form H b b) :
    DD (recipSigma k x) H Y Y ≤ lin k x H C := by
  let A (ε : ℝ) := ε • Hess w x + H
  have ha₀ : A 0 = H := by simp [A]
  have hA : Tendsto A (𝓝[>] 0) (𝓝 H) := by
    have hc' : Continuous A := (continuous_id.smul continuous_const).add continuous_const
    simpa only [ha₀] using hc'.continuousAt.continuousWithinAt (x := 0) (s := Ioi 0) |>.tendsto
  have hD : ContinuousAt (DD (recipSigma k x)) H :=
    (((recipSigma_fixed hp).fderiv_right (m := 1) (by norm_num)).fderiv_right
      (m := 0) (by norm_num)).continuousAt
  have hL : ContinuousAt (lin k x) H :=
    (lin_cd hp).continuousAt.comp (f := fun B => (x,B)) (continuousAt_const.prodMk continuousAt_id)
  have h₁ : ContinuousAt (fun B => DD (recipSigma k x) B Y Y) H :=
    (hD.clm_apply continuousAt_const).clm_apply continuousAt_const
  have h₂ : ContinuousAt (fun B => lin k x B C) H := hL.clm_apply continuousAt_const
  refine le_of_tendsto_of_tendsto (h₁.tendsto.comp hA) (h₂.tendsto.comp hA) ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε
  have hε' : 0 < ε := hε
  have hh' : (A ε).PosDef := ((Hess_w_pos x).smul hε').add_posSemidef hh
  have ha' : act (A ε) a = (ε+t) • act (Hess w x) a := by
    rw [show A ε = ε • Hess w x + H from rfl,act_add,act_smul,ha,add_smul]
  refine (inverse_concavity hk hkn hh' hy x).trans
    (lin_schur (g := g) hk hkn hh' hy hc ha' hz ?_)
  intro v b
  rw [show A ε = ε • Hess w x + H from rfl,form_add,form_smul]
  linarith only [h v b,mul_nonneg hε'.le (form_nn (Hess_w_pos x).posSemidef b)]

theorem LowerTest.schur (h : LowerTest u ψ x a) (hu : ContDiffAt ℝ 4 u x)
    (hk : 1 ≤ k) (hkn : k ≤ n) (hh : (Hess u x).PosSemidef)
    (hp : 0 < scaledSigma k x (Hess u x)) :
    DD (operator k) (x,Hess u x) (0,restricted u ψ x a) (0,restricted u ψ x a) ≤
      lin k x (Hess u x) (Hess (fun z => D2 u z a a) x) -
        lin k x (Hess u x) (Hess (ψ * directionForm a) x) := by
  have hc := cd4_to3 hu
  have hc' := cd3_to2 hc
  have hy := restricted_symm hc ψ a
  have hj : DD (operator k) (x,Hess u x) (0,restricted u ψ x a) (0,restricted u ψ x a) =
      DD (recipSigma k x) (Hess u x) (restricted u ψ x a) (restricted u ψ x a) :=
    (joint_right (recipSigma_cd hp) _).2
  rw [hj,← map_sub]
  have hψ : ContDiffAt ℝ 2 (ψ * directionForm a) x := h.smooth.mul (directionForm_cd x a)
  have hc'' := (isHermitian_hessianMatrix (cd4_pair hu a a)).sub
    (isHermitian_hessianMatrix hψ)
  refine semidefinite_schur (g := gradientPart x a (gradient ψ x)) hk hkn hh hp hy hc''
    (h.principal hc') (h.restricted_null hc) ?_
  intro b c
  rw [form_sub,form_Hess (cd4_pair hu a a),form_Hess hψ,form_Hess hc',
    restricted_form hc,pair_D2 hu]
  have hwn : 0 ≤ D2 w x c c := by
    rw [← form_Hess (w_cd2 x)]
    exact form_nn (Hess_w_pos x).posSemidef c
  linarith only [h.variation hu b c,mul_nonneg h.nonneg hwn]

def rankError (k : ℕ) (u ψ : E n → ℝ) (x a : E n) :=
  DD (operator k) (x,Hess u x) (a,fderiv ℝ (Hess u) x a) (a,fderiv ℝ (Hess u) x a) -
    DD (operator k) (x,Hess u x) (0,restricted u ψ x a) (0,restricted u ψ x a)

theorem RankEquation.test_ineq (h : RankEquation R k d f u) (hx : ‖x‖ < R)
    (ht : LowerTest u ψ x a) :
    lin k x (Hess u x) (Hess (ψ * directionForm a) x) ≤
      rankError k u ψ x a + powerRatio d f u x * d / u x * (ψ x * D2 w x a a) := by
  have hm := mem_disk.mpr hx.le
  have h1 := ht.schur (h.reg _ hm) h.degree h.dim.le (h.psd hm) (h.level _ hm)
  have h2 := h.rhs_lower hm a
  rw [ht.contact,h.second hx] at h2
  unfold rankError
  linarith only [h1,h2]

end CapillaryLp

