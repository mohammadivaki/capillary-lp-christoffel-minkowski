import CapillaryLp.RankEquation

/-! # The right side of the reciprocal equation -/
noncomputable section

open Set Metric Filter Topology
open scoped RealInnerProductSpace ContDiff

namespace CapillaryLp

variable {n : ℕ} {R : ℝ} {u v : E n → ℝ} {x y : E n}


variable {k : ℕ} {a b : E n} {d q θ : ℝ} {φ f s ψ : E n → ℝ}

theorem powerRatio_cd (hf : ContDiffAt ℝ 2 f x) (hu : ContDiffAt ℝ 2 u x)
    (hp : 0 < f x) (hq : 0 < u x) (d : ℝ) : ContDiffAt ℝ 2 (powerRatio d f u) x :=
  (hf.rpow_const_of_ne hp.ne').mul (hu.rpow_const_of_ne hq.ne')

theorem Jet.rpow_rel {g : ℝ → ℝ} {a b : ℝ} (hg : Jet g a b) (hp : 0 < g 0) (r : ℝ) :
    Jet (fun t => g t ^ r) (g 0 ^ r * (r * (a / g 0)))
      (g 0 ^ r * (r * (b / g 0) + r * (r-1) * (a / g 0)^2)) := by
  convert hg.rpow hp r using 1
  · rw [Real.rpow_sub_one hp.ne']
    ring
  · rw [Real.rpow_sub_one hp.ne',Real.rpow_sub_one hp.ne']
    ring

theorem powerRatio_jet (hf : ContDiffAt ℝ 2 f x) (hu : ContDiffAt ℝ 2 u x)
    (hp : 0 < f x) (hq : 0 < u x) (d : ℝ) (a : E n) :
    Jet (fun t => powerRatio d f u (x+t • a))
      (powerRatio d f u x * ((1+d) * (fderiv ℝ f x a / f x) - d * (fderiv ℝ u x a / u x)))
      (powerRatio d f u x * ((1+d) * (D2 f x a a / f x) - d * (D2 u x a a / u x) +
        d * (1+d) * (fderiv ℝ f x a / f x - fderiv ℝ u x a / u x)^2)) := by
  have he := ((Jet.along hf a).rpow_rel (by simpa) (1+d)).mul
    ((Jet.along hu a).rpow_rel (by simpa) (-d))
  simp only [zero_smul,add_zero] at he
  unfold powerRatio
  convert he using 1
  · ring
  · simp only [D2,DD]
    ring

namespace RankEquation

theorem rhs_pos (h : RankEquation R k d f u) (hx : x ∈ disk n R) : 0 < powerRatio d f u x :=
  mul_pos (Real.rpow_pos_of_pos (h.data.pos _ hx) _) (Real.rpow_pos_of_pos (h.pos _ hx) _)

theorem rhs_cd (h : RankEquation R k d f u) (hx : x ∈ disk n R) :
    ContDiffAt ℝ 2 (powerRatio d f u) x :=
  powerRatio_cd (h.data.reg _ hx) (h.reg.c3.c2 _ hx) (h.data.pos _ hx) (h.pos _ hx) d

theorem rhs_rim (h : RankEquation R k d f u) (hx : ‖x‖ = R) :
    fderiv ℝ (powerRatio d f u) x x ≤ powerRatio d f u x := by
  have hm := mem_disk.mpr hx.le
  have he := (Jet.along (h.rhs_cd hm) x).first.unique
    (powerRatio_jet (h.data.reg _ hm) (h.reg.c3.c2 _ hm) (h.data.pos _ hm) (h.pos _ hm) d x).first
  rw [he,h.convex.robin _ hx,div_self (h.pos _ hm).ne']
  have hb : fderiv ℝ f x x / f x ≤ 1 :=
    (div_le_one (h.data.pos _ hm)).mpr (sub_nonneg.mp (h.data.boundary _ hx))
  refine mul_le_of_le_one_right (h.rhs_pos hm).le ?_
  linarith only [mul_le_mul_of_nonneg_left hb (add_nonneg zero_le_one h.exponent)]

theorem rhs_lower (h : RankEquation R k d f u) (hx : x ∈ disk n R) (a : E n) :
    -(powerRatio d f u x * d / u x) * D2 u x a a ≤ D2 (powerRatio d f u) x a a := by
  have he := (Jet.along (h.rhs_cd hx) a).unique
    (powerRatio_jet (h.data.reg _ hx) (h.reg.c3.c2 _ hx) (h.data.pos _ hx) (h.pos _ hx) d a)
  change _ ≤ DD (powerRatio d f u) x a a
  rw [he]
  have h0 := h.exponent
  have h1 := div_nonneg (h.data.convex _ hx a) (h.data.pos _ hx).le
  have h2 := h.rhs_pos hx
  have h3 := sq_nonneg (fderiv ℝ f x a / f x - fderiv ℝ u x a / u x)
  rw [show -(powerRatio d f u x * d / u x) * D2 u x a a =
    powerRatio d f u x * (-(d * (D2 u x a a / u x))) by ring]
  apply mul_le_mul_of_nonneg_left _ h2.le
  linarith only [mul_nonneg (add_nonneg zero_le_one h0) h1,
    mul_nonneg (mul_nonneg h0 (add_nonneg zero_le_one h0)) h3]

end RankEquation

end CapillaryLp

