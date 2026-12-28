import CapillaryLp.Ellipticity

/-! # The structural conditions and the equation in Theorem 5.1 -/
noncomputable section

open Set Metric Filter Topology
open scoped RealInnerProductSpace ContDiff

namespace CapillaryLp

variable {n : ℕ} {R : ℝ} {u v : E n → ℝ} {x y : E n}

open Matrix
open scoped Matrix.Norms.Elementwise


variable {k : ℕ} {a b : E n} {d q θ : ℝ} {φ f s ψ : E n → ℝ}

def powerRatio (d : ℝ) (f u : E n → ℝ) (x : E n) := f x ^ (1+d) * u x ^ (-d)

structure ConvexDatum (R : ℝ) (f : E n → ℝ) : Prop where
  reg : C2 R f
  pos : Positive R f
  convex : ∀ x ∈ disk n R, ∀ b, 0 ≤ D2 f x b b
  boundary : ∀ x, ‖x‖ = R → 0 ≤ height f x

structure RankEquation (R : ℝ) (k : ℕ) (d : ℝ) (f u : E n → ℝ) : Prop where
  radius : 0 < R
  degree : 1 ≤ k
  dim : k < n
  exponent : 0 ≤ d
  data : ConvexDatum R f
  reg : C4 R u
  pos : Positive R u
  convex : ConvexRobin R u
  level : ∀ x ∈ disk n R, 0 < scaledSigma k x (Hess u x)
  eqn : ∀ x ∈ disk n R, recipSigma k x (Hess u x) = powerRatio d f u x

theorem cd_lift {m : WithTop ℕ∞} (hs : ContDiffAt ℝ m s x) : ContDiffAt ℝ m (lift s) x :=
  (show ContDiffAt ℝ m w x from cd_w (X := id) contDiffAt_id).mul hs

theorem cd_transform (hφ : ContDiffAt ℝ 2 φ x) (h : 0 < φ x) (k : ℕ) (q : ℝ) :
    ContDiffAt ℝ 2 (transform k q φ) x :=
  hφ.rpow_const_of_ne h.ne'

theorem datum_of_spherical (hθ : Acute θ) (hf : C2 (Real.tan θ) f)
    (hp : Positive (Real.tan θ) f)
    (hc : ∀ x ∈ disk n (Real.tan θ), ∀ b, 0 ≤ tau f x b b)
    (hb : ∀ x, ‖x‖ = Real.tan θ →
      fderiv ℝ f x (mu (Real.tan θ) x) ≤ Real.cot θ * f x) :
    ConvexDatum (Real.tan θ) (lift f) where
  reg := fun _ hx => cd_lift (hf _ hx)
  pos := fun x hx => mul_pos (w_pos x) (hp x hx)
  convex := by
    intro x hx b
    have h := hc x hx b
    rwa [tau_eq (hf x hx),le_div_iff₀ (w_pos x),zero_mul] at h
  boundary := by
    intro x hx
    apply (mu_le_iff hθ.tan_pos (hf.diff (mem_disk.mpr hx.le))).mp
    rw [show (Real.tan θ)⁻¹ = Real.cot θ by rw [Real.cot_eq_cos_div_sin,Real.tan_eq_sin_div_cos,inv_div]]
    exact hb x hx

theorem Admissible.datum (h : Admissible θ k q φ) (hθ : Acute θ) :
    ConvexDatum (Real.tan θ) (lift (transform k q φ)) :=
  datum_of_spherical hθ (fun x hx => cd_transform (h.smooth.reg x hx) (h.pos x hx) _ _)
    (fun x hx => Real.rpow_pos_of_pos (h.pos x hx) _) h.convex h.conormal

theorem reciprocal_equation (hk : 1 ≤ k) (hkn : k ≤ n) (hq : 1 ≤ q)
    (hφ : 0 < φ x) (hu : 0 < u x) (he : sigma k u x = support u x ^ (q-1) * φ x) :
    0 < scaledSigma k x (Hess u x) ∧
    recipSigma k x (Hess u x) =
      powerRatio ((q-1)/k) (lift (transform k q φ)) u x := by
  have hw := w_pos x
  have h0 : 0 < (k:ℝ) := by exact_mod_cast (show 0 < k by omega)
  have h1 : 0 < q + k - 1 := by linarith
  have hg : scaledSigma k x (Hess u x) =
      u x ^ (q-1) * φ x / w x ^ (q+k-1) := by
    have hh := scaledSigma_eq hkn u x
    rw [he,support,Real.div_rpow hu.le hw.le] at hh
    rw [show q + k - 1 = q-1+k by ring,Real.rpow_add hw,Real.rpow_natCast]
    field_simp at hh ⊢
    linarith only [hh]
  refine ⟨by rw [hg]; positivity,?_⟩
  rw [recipSigma,hg,powerRatio,lift,transform,
    Real.div_rpow (by positivity) (by positivity),
    Real.mul_rpow (by positivity) hφ.le,← Real.rpow_mul hu.le,← Real.rpow_mul hw.le,
    Real.mul_rpow hw.le (by positivity),← Real.rpow_mul hφ.le]
  have h2 : (q - 1) * (-(1:ℝ) / k) = -((q-1)/k) := by ring
  have h3 : (q + k - 1) * (-(1:ℝ) / k) = -(1+(q-1)/k) := by field_simp; ring
  have h4 : -(1/(q+k-1)) * (1+(q-1)/k) = -(1:ℝ)/k := by field_simp; ring
  rw [h2,h3,h4,Real.rpow_neg hw.le,div_inv_eq_mul]
  ring

theorem RankEquation.psd (h : RankEquation R k d f u) (hx : x ∈ disk n R) :
    (Hess u x).PosSemidef := by
  have hc := h.reg.c3.c2 _ hx
  refine psd_form (isHermitian_hessianMatrix hc) fun b => ?_
  rw [form_Hess hc]
  exact h.convex.nn _ hx b

theorem RankEquation.elliptic (h : RankEquation R k d f u) (hx : x ∈ disk n R)
    (ha : a ≠ 0) : 0 < lin k x (Hess u x) (outer a a) :=
  lin_strict h.degree h.dim (h.psd hx) (h.level _ hx) ha

end CapillaryLp

