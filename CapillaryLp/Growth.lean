import CapillaryLp.SupportBounds
import CapillaryLp.DiskIntegral
import CapillaryLp.Scale

/-! # Uniform bounds for the maximum of the support

The two applications of Aleksandrov–Fenchel exchange the solution and the
round cap. The lower estimate for their self-pairing uses a ball on which
the affine support is at least one quarter of its maximum.
-/
noncomputable section

open Set Metric Filter Topology
open scoped RealInnerProductSpace ContDiff

namespace CapillaryLp

variable {n : ℕ} {R : ℝ} {u v : E n → ℝ} {x y : E n}

variable {a b L H : ℝ} {k : ℕ}

structure Growth (R : ℝ) (k : ℕ) (b L H a : ℝ) (u : E n → ℝ) : Prop where
  cap : Cap R u
  pos : Positive R u
  low : 0 ≤ a
  high : a ≤ b
  lower : ∀ x ∈ disk n R, L * u x ^ a ≤ area k u x
  upper : ∀ x ∈ disk n R, area k u x ≤ H * u x ^ a

theorem Growth.quarter (h : Growth R k b L H a u) {M : ℝ} (hm : 0 < M)
    (hq : M/4 ≤ u y) : (1/4:ℝ)^b * M^a ≤ u y^a := by
  have hp := Real.rpow_pos_of_pos hm a
  refine le_trans (mul_le_mul_of_nonneg_right
    (Real.rpow_le_rpow_of_exponent_ge (by norm_num : (0:ℝ) < 1/4)
      (by norm_num) h.high) hp.le) ?_
  rw [← Real.mul_rpow (by norm_num) hm.le]
  exact Real.rpow_le_rpow (by positivity) (by linarith) h.low

theorem Growth.self_lower (h : Growth R k b L H a u) (hn : 0 < n) (hR : 0 < R)
    (hl : 0 < L) (hx : x ∈ disk n R) (hm : ∀ z ∈ disk n R, u z ≤ u x) :
    (ballVol n (R/8) * (L * (1/4:ℝ)^b / 4)) * u x * u x^a ≤ pairing R k u u := by
  have hp := h.pos _ hx
  have hc : ContinuousOn (fun y => u y * area k u y) (disk n R) :=
    h.cap.reg.cont.mul (area_cont h.cap.reg k)
  have he : ballVol n (R/8) * (L * (1/4:ℝ)^b / 4) * u x * u x^a =
      ballVol n (R/8) * (u x/4 * (L * ((1/4:ℝ)^b * u x^a))) := by ring
  rw [he]
  refine integral_lower hc
    (fun z hz => (mul_pos (h.pos _ hz) (area_pos h.cap _ hz)).le)
    ((patch_subset hx).trans (half_subset n hR)) ?_
  intro y hy
  have hy' := half_subset n hR (patch_subset hx hy)
  have hq := h.cap.patch hn hR hx hm hy
  exact mul_le_mul hq ((mul_le_mul_of_nonneg_left (h.quarter hp hq) hl.le).trans
    (h.lower _ hy')) (by positivity) (h.pos _ hy').le

theorem Growth.cross_upper (h : Growth R k b L H a u) (hh : 0 < H) (hR : 0 < R)
    (hm : ∀ z ∈ disk n R, u z ≤ u x) {B : ℝ}
    (hb : ∀ y ∈ disk n R, model R y ≤ B) :
    pairing R k (model R) u ≤ (ballVol n R * (B * H)) * u x^a := by
  have hc : ContinuousOn (fun y => model R y * area k u y) (disk n R) :=
    (model_cap n R).reg.cont.mul (area_cont h.cap.reg k)
  rw [mul_assoc,mul_assoc]
  refine integral_upper hc ?_
  intro y hy
  have hb' := (model_pos hR y).le.trans (hb _ hy)
  exact mul_le_mul (hb _ hy) ((h.upper _ hy).trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow (h.pos _ hy).le (hm y hy) h.low) hh.le)) (area_pos h.cap k hy).le hb'

theorem Growth.model_upper (h : Growth R k b L H a u)
    (hx : x ∈ disk n R) (hm : ∀ z ∈ disk n R, u z ≤ u x) {C : ℝ}
    (hc : ∀ y ∈ disk n R, area k (model R) y ≤ C) :
    pairing R k u (model R) ≤ ballVol n R * C * u x := by
  have hf : ContinuousOn (fun y => u y * area k (model R) y) (disk n R) :=
    h.cap.reg.cont.mul (area_cont (model_cap n R).reg k)
  rw [mul_assoc,mul_comm C]
  exact integral_upper hf fun y hy => mul_le_mul (hm _ hy) (hc _ hy)
    (area_pos (model_cap n R) _ hy).le (h.pos _ hx).le

theorem growth_maximum (hn : 0 < n) (hR : 0 < R) (hk : k ≤ n) (hbk : b < k)
    (hl : 0 < L) (hh : 0 < H) :
    ∃ l M : ℝ, 0 < l ∧ l ≤ 1 ∧ 1 ≤ M ∧ ∀ (u : E n → ℝ) (a : ℝ),
      Growth R k b L H a u → ∀ x ∈ disk n R, (∀ y ∈ disk n R, u y ≤ u x) →
        l ≤ u x ∧ u x ≤ M := by
  have hv := model_cap n R
  have hp := model_positive n hR
  obtain ⟨B,hB,hB'⟩ := cont_bounded hv.reg.cont
  obtain ⟨C,hC,hC'⟩ := cont_bounded (area_cont hv.reg k)
  have hB0 := zero_lt_one.trans_le hB
  have hC0 := zero_lt_one.trans_le hC
  have hd := ballVol_pos n hR
  have hd' := ballVol_pos n (show 0 < R/8 by positivity)
  have hvv := pairing_pos hn hR hv hv hp hp hk
  obtain ⟨l,M,hl',hl1,hm1,he⟩ := scale_bounds
    (A := ballVol n (R/8) * (L * (1/4:ℝ)^b / 4)) (B := ballVol n R * (B * H))
    (C := ballVol n R * C) (by positivity) (by positivity) (by positivity) hvv hbk
  refine ⟨l,M,hl',hl1,hm1,?_⟩
  intro u a h x hx hm
  exact he a (u x) _ _ _ h.high (h.pos _ hx) (pairing_pos hn hR h.cap hv h.pos hp hk)
    (pairing_pos hn hR hv h.cap hp h.pos hk) (h.self_lower hn hR hl hx hm)
    (h.cross_upper hh hR hm hB') (h.model_upper hx hm hC')
    (pairing_af hn hR h.cap hv h.pos hp hk) (pairing_af hn hR hv h.cap hp h.pos hk)


end CapillaryLp

