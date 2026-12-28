import CapillaryLp.Quadratic
import CapillaryLp.Dilation
import CapillaryLp.PrescribedBounds

/-! # Comparison of the volumes of two gradient images -/
noncomputable section

open Set Metric Filter Topology
open scoped RealInnerProductSpace ContDiff

namespace CapillaryLp

variable {n : ℕ} {R : ℝ} {u v : E n → ℝ} {x y : E n}

variable {a b d M L H t r : ℝ} {k : ℕ}

theorem mass_lower_patch (hu : Strict R u) (ht : 0 < t) (hk : k ≤ n)
    (hx : x ∈ disk n R) (hd : ∀ y ∈ closedBall ((3/8:ℝ) • x) (R/8), d ≤ md k (Hess u y) 1) :
    ballVol n (R/8) * d * t^k ≤ mass (R/2) t u := by
  have hR := (norm_nonneg _).trans (mem_disk.mp hx)
  have hs := hu.mono (show R/2 ≤ R by linarith)
  rw [mul_assoc]
  refine integral_lower (mass_cont hs.reg t) ?_ (patch_subset hx) ?_
  · intro y hy
    rw [← pert_Hess (hs.reg _ hy)]
    exact ((hs.pert_strict ht).pd hy).det_pos.le
  · intro y hy
    exact (mul_le_mul_of_nonneg_right (hd _ hy) (pow_pos ht k).le).trans
      (det_lower (hs.pd (patch_subset hx hy)).posSemidef ht.le hk)

theorem mass_upper_rescale (hu : Strict R u) (hR : 0 < R) (hk : 1 ≤ k) (hkn : k ≤ n)
    (ht : 1 ≤ t) (hr : 0 < r) (hr' : r ≤ 1) (hm : ∀ y ∈ disk n R, ‖gradient u y‖ ≤ M)
    (hh : ∀ y ∈ disk n R, md k (Hess u y) 1 ≤ H) (he : (t*r)^k * H ≤ 1) :
    mass R t (rescale r u) ≤ t^(k-1) * ballVol n (R+M) + ballVol n R * 2^n := by
  have hy' (y : E n) (hy : y ∈ disk n R) : r • y ∈ disk n R :=
    along_mem' hR.le hy ⟨hr.le,hr'⟩
  apply mass_upper (hu.rescale hR hr hr') hk ht
  · intro y hy
    rw [rescale_grad hr (hu.reg.diff (hy' _ hy))]
    exact hm _ (hy' _ hy)
  · intro y hy
    rw [rescale_Hess hr (hu.reg _ (hy' y hy)),smul_smul,md_smul _ hkn]
    have ht0 := zero_lt_one.trans_le ht
    exact (mul_le_mul_of_nonneg_left (hh _ (hy' _ hy)) (by positivity)).trans he

theorem mass_comparison (hn : 0 < n) (hR : 0 < R) (hu : Cap R u) (hk : 1 ≤ k) (hkn : k ≤ n)
    (ht : 1 ≤ t) (hr : 0 < r) (hr' : r ≤ 1) (hm : ∀ y ∈ disk n R, ‖gradient u y‖ ≤ M)
    (hh : ∀ y ∈ disk n R, md k (Hess u y) 1 ≤ H) (he : (t*r)^k * H ≤ 1)
    (hx : x ∈ disk n R) (hd : ∀ y ∈ closedBall ((3/8:ℝ) • x) (R/8), d ≤ md k (Hess u y) 1)
    (hp : u 0 < R^2 / 8 * r / t) :
    ballVol n (R/8) * d * t^k ≤ t^(k-1) * ballVol n (R+M) + ballVol n R * 2^n := by
  have ht0 := zero_lt_one.trans_le ht
  refine (mass_lower_patch hu.strictOn ht0 hkn hx hd).trans
    (le_trans ?_ (mass_upper_rescale hu.strictOn hR hk hkn ht hr hr' hm hh he))
  refine mass_mono hR ht0 hu.strictOn (hu.strictOn.rescale hR hr hr')
    (fun _ hy => (rescale_error hn hu hy hr hr').1) ?_
  intro y hy
  refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left (rescale_error hn hu hy hr hr').2 ht0.le) ?_
  rw [← mul_div_assoc,div_lt_iff₀ hr,mul_comm]
  exact (lt_div_iff₀ ht0).mp hp

theorem scale_selection (hk : 1 ≤ k) {c D E : ℝ} (hc : 0 < c) (hd : 0 < D)
    (he : 0 < E) (hh : 0 < H) :
    ∃ t r : ℝ, 1 ≤ t ∧ 0 < r ∧ r ≤ 1 ∧ (t*r)^k * H ≤ 1 ∧
      t^(k-1) * D + E < c * t^k := by
  let t := 1 + (D+E)/c
  have ht : 1 ≤ t := le_add_of_nonneg_right (by positivity)
  have ht0 := zero_lt_one.trans_le ht
  have ht' : D + E < c*t := by
    unfold t
    rw [mul_add,mul_div_cancel₀ _ hc.ne']
    linarith
  let r := (1 / (1+H))/t
  have hr : 0 < r := by unfold r; positivity
  have htr : t*r = 1/(1+H) := mul_div_cancel₀ _ ht0.ne'
  have hu : t*r ≤ 1 := by rw [htr,div_le_iff₀ (by positivity)]; linarith
  refine ⟨t,r,ht,hr,(le_mul_of_one_le_left hr.le ht).trans hu,?_,?_⟩
  · have hpow : (t*r)^k ≤ t*r := by
      simpa using pow_le_pow_of_le_one (by positivity : 0 ≤ t*r) hu hk
    refine le_trans (mul_le_mul_of_nonneg_right hpow hh.le) ?_
    rw [htr,div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
    linarith
  · have h := mul_lt_mul_of_pos_left ht' (pow_pos ht0 (k-1))
    have hj : t^(k-1)*t = t^k := by rw [← pow_succ,Nat.sub_add_cancel hk]
    have h₀ := le_mul_of_one_le_left he.le (one_le_pow₀ ht (n := k-1))
    linarith only [h,h₀,congrArg (c * ·) hj]

theorem pole_lower (hn : 0 < n) (hR : 0 < R) (hk : 1 ≤ k) (hkn : k ≤ n)
    (hm : 0 < M) (hd : 0 < d) (hh : 0 < H) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ u : E n → ℝ, Cap R u → (∀ y ∈ disk n R, ‖gradient u y‖ ≤ M) →
      (∀ y ∈ disk n R, md k (Hess u y) 1 ≤ H) → ∀ x ∈ disk n R,
      (∀ y ∈ closedBall ((3/8:ℝ) • x) (R/8), d ≤ md k (Hess u y) 1) → δ ≤ u 0 := by
  obtain ⟨t,r,ht,hr,hr',he,hlt⟩ := scale_selection hk
    (mul_pos (ballVol_pos n (show 0 < R/8 by positivity)) hd)
    (ballVol_pos n (show 0 < R+M by positivity)) (mul_pos (ballVol_pos n hR)
      (by positivity : 0 < (2:ℝ)^n)) hh
  have ht0 := zero_lt_one.trans_le ht
  refine ⟨R^2 / 8 * r / t,by positivity,?_⟩
  intro u hu hgrad hmd x hx hp
  exact le_of_not_gt fun h => hlt.not_ge
    (mass_comparison hn hR hu hk hkn ht hr hr' hgrad hmd he hx hp h)


end CapillaryLp

