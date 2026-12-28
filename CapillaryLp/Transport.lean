import CapillaryLp.FlatDerivative
import CapillaryLp.JetProduct

/-! # The spatial derivatives of the reciprocal operator -/
noncomputable section

open Set Metric Filter Topology
open scoped RealInnerProductSpace ContDiff

namespace CapillaryLp

variable {n : ℕ} {R : ℝ} {u v : E n → ℝ} {x y : E n}

open Matrix
open scoped Matrix.Norms.Elementwise

variable {k : ℕ} {H P Y Z : Mat n} {a b : E n}

abbrev operator (k : ℕ) (p : E n × Mat n) := recipSigma k p.1 p.2

def correction (x : E n) (H : Mat n) (a : E n) := symOuter (act H a) (drift x)

theorem D_scaledSigma_H (hk : k ≤ n) (x : E n) (H Y : Mat n) :
    HasDerivAt (fun t : ℝ => scaledSigma k x (H+t • Y))
      ((n.choose k:ℝ) * w x^2 * (k * slot k H (flatMetric x) Y)) 0 := by
  have he := md_hasDeriv hk (Jet.line H Y).first (hasDerivAt_const (0:ℝ) (flatMetric x))
  simp only [zero_smul,add_zero,map_zero,mul_zero] at he
  exact he.const_mul _

theorem D_operator_x (hk : k ≤ n) (hh : H.IsHermitian) (hp : 0 < scaledSigma k x H)
    (a : E n) : fderiv ℝ (operator k) (x,H) (a,0) =
      fderiv ℝ (operator k) (x,H) (0,correction x H a) := by
  let V := correction x H a
  have he := D_scaledSigma_x hk hh x a
  have hd := D_scaledSigma_H hk x H V
  have hu := he.rpow_const (p := -(1:ℝ)/k) (Or.inl (by simpa using hp.ne'))
  have hv := hd.rpow_const (p := -(1:ℝ)/k) (Or.inl (by simpa using hp.ne'))
  have h1 := (joint_left (recipSigma_cd hp) a).unique hu
  have h2 := (Jet.along (recipSigma_fixed hp) V).first.unique hv
  simp only [zero_smul,add_zero] at h1 h2
  exact h1.trans (h2.symm.trans (joint_right (recipSigma_cd hp) V).1.symm)

theorem D_operator_H (hp : 0 < scaledSigma k x H) (Y : Mat n) :
    fderiv ℝ (operator k) (x,H) (0,Y) = -lin k x H Y := by
  have h := (joint_right (recipSigma_cd hp) Y).1
  change _ = -(-((fderiv ℝ (recipSigma k x) H) Y))
  rw [neg_neg]
  exact h

theorem correction_deriv (x b : E n) (H Y : Mat n) (a : E n) :
    HasDerivAt (fun t : ℝ => correction (x + t • b) (H+t • Y) a)
      (symOuter (act Y a) (drift x) +
        symOuter (act H a) (fderiv ℝ drift x b)) 0 := by
  have he := (Jet.bilinear (symTensor n) (Jet.line (act H a) (act Y a))
    (Jet.along (drift_cd x) b)).first
  simp only [zero_smul,add_zero] at he
  refine he.congr_of_eventuallyEq (Eventually.of_forall fun t => ?_)
  change correction (x+t • b) (H+t • Y) a = _
  rw [correction,act_add,act_smul]
  rfl

theorem scaledSigma_eventually (hp : 0 < scaledSigma k x H) (b : E n) (Y : Mat n) :
    ∀ᶠ t : ℝ in 𝓝 0, 0 < scaledSigma k (x+t • b) (H+t • Y) := by
  exact line_near (scaledSigma_cd k x H) hp (b,Y)

theorem DD_operator_x (hk : k ≤ n) (hh : H.IsHermitian) (hp : 0 < scaledSigma k x H)
    (a b : E n) (hy : Y.IsHermitian) :
    DD (operator k) (x,H) (b,Y) (a,0) =
      DD (operator k) (x,H) (b,Y) (0,correction x H a) +
        fderiv ℝ (operator k) (x,H)
          (0,symOuter (act Y a) (drift x) + symOuter (act H a) (fderiv ℝ drift x b)) := by
  have h2 := DD_line_const (recipSigma_cd hp) (b,Y) (a,0)
  have h3 := DD_line_var (recipSigma_cd hp) (b,Y) ((hasDerivAt_const (0:ℝ) (0:E n)).prodMk
    (correction_deriv x b H Y a))
  simp only [zero_smul,add_zero] at h3
  refine h2.unique (h3.congr_of_eventuallyEq ?_)
  filter_upwards [scaledSigma_eventually hp b Y] with t ht
  apply D_operator_x hk _ ht
  rw [IsHermitian,conjTranspose_add,conjTranspose_smul,hh.eq,hy.eq,star_trivial]

end CapillaryLp

