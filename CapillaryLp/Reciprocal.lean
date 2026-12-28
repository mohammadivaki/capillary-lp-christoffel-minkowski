import CapillaryLp.Radii
import CapillaryLp.Jet

/-! # The reciprocal of the normalized elementary symmetric function -/
noncomputable section

open Set Metric Filter Topology
open scoped RealInnerProductSpace ContDiff

namespace CapillaryLp

variable {n : ℕ} {R : ℝ} {u v : E n → ℝ} {x y : E n}

open Matrix
open scoped Matrix.Norms.Elementwise

variable {k : ℕ} {H P Y Z : Mat n} {a b : E n}

def flatMetric (x : E n) := w x • Hess w x

def scaledSigma (k : ℕ) (x : E n) (H : Mat n) :=
  ((n.choose k:ℝ) * w x^2) * md k H (flatMetric x)

def recipSigma (k : ℕ) (x : E n) (H : Mat n) := scaledSigma k x H ^ (-(1:ℝ)/k)

/-- The positive linearization in the Hessian variable. -/
def lin (k : ℕ) (x : E n) (H : Mat n) : Mat n →L[ℝ] ℝ :=
  -fderiv ℝ (recipSigma k x) H

theorem flatMetric_eq (x : E n) :
    flatMetric x = 1 + (-(w x^2)⁻¹) • vecMulVec x.ofLp x.ofLp := by
  rw [flatMetric,Hess_w_rank_one,smul_inv_smul₀ (w_pos x).ne']

theorem flatMetric_pos (x : E n) : (flatMetric x).PosDef :=
  (Hess_w_pos x).smul (w_pos x)

theorem flatMetric_cd (x : E n) : ContDiffAt ℝ 2 flatMetric x :=
  (w_cd2 x).smul (cd4_Hess (w_cd4 x))

theorem scaledSigma_eq (hk : k ≤ n) (u : E n → ℝ) (x : E n) :
    scaledSigma k x (Hess u x) * w x ^ k = sigma k u x := by
  rw [scaledSigma,flatMetric,md_smul_right hk,sigma,det_Hess_w,area,mixedHess,div_inv_eq_mul,
    pow_add]
  have he : w x ^ n = w x ^ k * w x ^ (n-k) := by rw [← pow_add,Nat.add_sub_of_le hk]
  rw [he]
  ring

theorem scaledSigma_pos (hkn : k ≤ n) (hh : H.PosDef) (x : E n) :
    0 < scaledSigma k x H := by
  have hc : 0 < (n.choose k:ℝ) := by exact_mod_cast Nat.choose_pos hkn
  exact mul_pos (mul_pos hc (pow_pos (w_pos _) _)) (md_pos hh (flatMetric_pos _) k)

theorem scaledSigma_cd (k : ℕ) (x : E n) (H : Mat n) :
    ContDiffAt ℝ 2 (Function.uncurry (scaledSigma k)) (x,H) := by
  have hw : ContDiffAt ℝ 2 (fun p : E n × Mat n => w p.1) (x,H) :=
    (w_cd2 x).comp (g := w) (x,H) contDiffAt_fst
  have hp : ContDiffAt ℝ 2 (fun p : E n × Mat n => flatMetric p.1) (x,H) :=
    (flatMetric_cd x).comp (x,H) contDiffAt_fst
  exact (contDiffAt_const.mul (hw.pow 2)).mul (md_cd contDiffAt_snd hp k)

theorem recipSigma_cd (hp : 0 < scaledSigma k x H) :
    ContDiffAt ℝ 2 (Function.uncurry (recipSigma k)) (x,H) :=
  (scaledSigma_cd k x H).rpow_const_of_ne hp.ne'

theorem recipSigma_fixed (hp : 0 < scaledSigma k x H) :
    ContDiffAt ℝ 2 (recipSigma k x) H :=
  (recipSigma_cd hp).comp H (contDiffAt_const.prodMk contDiffAt_id)

scoped instance matDualGroup : NormedAddCommGroup (Mat n →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedAddCommGroup (E := Mat n) (F := ℝ) (σ₁₂ := RingHom.id ℝ)

scoped instance matDualNormedSpace : NormedSpace ℝ (Mat n →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedSpace (E := Mat n) (F := ℝ) (σ₁₂ := RingHom.id ℝ)

theorem lin_cd (hp : 0 < scaledSigma k x H) :
    ContDiffAt ℝ 1 (Function.uncurry (lin (n := n) k)) (x,H) := by
  let G (p : E n × Mat n) := recipSigma k p.1
  have he : ContDiffAt ℝ 2 (Function.uncurry G) ((x,H),H) :=
    (recipSigma_cd hp).comp ((x,H),H) ((contDiffAt_fst.fst).prodMk contDiffAt_snd)
  exact (he.fderiv (g := Prod.snd) contDiffAt_snd (by norm_num : (1:WithTop ℕ∞) + 1 ≤ 2)).neg

theorem D_md_left (hk : k ≤ n) (H P Y : Mat n) :
    fderiv ℝ (fun A => md k A P) H Y = k * slot k H P Y := by
  have hc : ContDiffAt ℝ 2 (fun A => md k A P) H :=
    md_cd contDiffAt_id contDiffAt_const k
  have he := md_hasDeriv hk (Jet.line H Y).first (hasDerivAt_const (0:ℝ) P)
  simp only [zero_smul,add_zero,map_zero,mul_zero] at he
  exact (Jet.along hc Y).first.unique he

theorem lin_eq (hk : 1 ≤ k) (hkn : k ≤ n) (hp : 0 < scaledSigma k x H) (Y : Mat n) :
    lin k x H Y = (recipSigma k x H / md k H (flatMetric x)) * slot k H (flatMetric x) Y := by
  have hc : 0 < (n.choose k:ℝ) * w x^2 :=
    mul_pos (by exact_mod_cast Nat.choose_pos hkn) (pow_pos (w_pos x) _)
  have he : 0 < md k H (flatMetric x) := pos_of_mul_pos_right hp hc.le
  let f (A : Mat n) := md k A (flatMetric x)
  have hd : DifferentiableAt ℝ f H :=
    (show ContDiffAt ℝ 2 f H from md_cd contDiffAt_id contDiffAt_const k).differentiableAt
      (by norm_num)
  have hg := (hd.hasFDerivAt.const_smul ((n.choose k:ℝ) * w x^2)).rpow_const
    (p := -(1:ℝ)/k) (Or.inl hp.ne')
  have hk' : 0 < (k:ℝ) := by exact_mod_cast (show 0 < k by omega)
  rw [lin,show fderiv ℝ (recipSigma k x) H = _ from hg.fderiv]
  change -((-(1:ℝ)/k * scaledSigma k x H ^ (-(1:ℝ)/k-1)) *
    ((n.choose k * w x^2) * fderiv ℝ (fun A => md k A (flatMetric x)) H Y)) = _
  rw [D_md_left hkn,Real.rpow_sub_one hp.ne',recipSigma,scaledSigma]
  have hw := w_pos x
  have hh : 0 < (n.choose k:ℝ) := by exact_mod_cast Nat.choose_pos hkn
  field_simp

end CapillaryLp

