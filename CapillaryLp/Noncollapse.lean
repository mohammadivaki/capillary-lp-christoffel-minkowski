import CapillaryLp.CompareMass
import CapillaryLp.Problem

/-! # The uniform height estimate of Section 3

For the rescaled support v(x) = u(rx)/r the kth Hessian density is O(r^k),
whereas u ≤ v ≤ u + u(0)/r. The gradient image comparison applied to
|x|²/2 + t u and |x|²/2 + t v bounds u(0) below. Evenness enters only
in passing from the value at the pole to the lower bound on the cap.
-/
noncomputable section

open Set Metric Filter Topology
open scoped RealInnerProductSpace ContDiff

namespace CapillaryLp

variable {n : ℕ} {R : ℝ} {u v : E n → ℝ} {x y : E n}

variable {a b d M l h L H p q θ : ℝ} {k : ℕ}

theorem Growth.md_upper (hu : Growth R k b L H a u) (hh : 0 < H)
    (hk : k ≤ n) (hm : 1 ≤ M) (hmax : ∀ x ∈ disk n R, u x ≤ M) (hx : x ∈ disk n R) :
    md k (Hess u x) 1 ≤ (Real.sqrt (1+R^2)^3)^(n-k) * (H * M^b) := by
  have hp := hu.cap.Hess_posDef hx
  have he := (md_w_comparison hp.posSemidef x hk).2
  have hw := w_pos x
  have hM := zero_lt_one.trans_le hm
  refine he.trans (mul_le_mul (pow_le_pow_left₀ (by positivity)
    (pow_le_pow_left₀ hw.le (w_le hx) 3) _) ?_ (area_pos hu.cap k hx).le (by positivity))
  exact (hu.upper _ hx).trans (mul_le_mul_of_nonneg_left
    ((Real.rpow_le_rpow (hu.pos _ hx).le (hmax _ hx) hu.low).trans
      (Real.rpow_le_rpow_of_exponent_le hm hu.high)) hh.le)

theorem Growth.md_patch (hu : Growth R k b L H a u) (hn : 0 < n) (hR : 0 < R)
    (hk : k ≤ n) (hl : 0 < L) (hd : 0 < d) (hd' : d ≤ 1) (hx : x ∈ disk n R)
    (hm : ∀ z ∈ disk n R, u z ≤ u x) (hmax : d ≤ u x)
    (hy : y ∈ closedBall ((3/8:ℝ) • x) (R/8)) :
    L * (d/4)^b ≤ md k (Hess u y) 1 := by
  have hy' := half_subset n hR (patch_subset hx hy)
  have he := (md_w_comparison (hu.cap.Hess_posDef hy').posSemidef y hk).1
  refine le_trans ?_ ((hu.lower _ hy').trans he)
  refine mul_le_mul_of_nonneg_left ?_ hl.le
  exact (Real.rpow_le_rpow_of_exponent_ge (by positivity : 0 < d/4) (by linarith)
    hu.high).trans (Real.rpow_le_rpow (by positivity)
      (by linarith [hu.cap.patch hn hR hx hm hy]) hu.low)

theorem growth_height (hn : 0 < n) (hR : 0 < R) (hk : 1 ≤ k) (hkn : k ≤ n)
    (hbk : b < k) (hl : 0 < L) (hh : 0 < H) :
    ∃ δ M : ℝ, 0 < δ ∧ 1 ≤ M ∧ ∀ (u : E n → ℝ) (a : ℝ), Growth R k b L H a u →
      δ ≤ u 0 ∧ (∀ x ∈ disk n R, u x ≤ M) ∧ (∀ x ∈ disk n R, ‖gradient u x‖ ≤ M/R) := by
  obtain ⟨d,M,hd,hd',hm,hb⟩ := growth_maximum hn hR hkn hbk hl hh
  have hm0 := zero_lt_one.trans_le hm
  obtain ⟨δ,hδ,he⟩ := pole_lower hn hR hk hkn (M := M/R) (d := L * (d/4)^b)
    (H := (Real.sqrt (1+R^2)^3)^(n-k) * (H * M^b)) (by positivity) (by positivity) (by positivity)
  refine ⟨δ,M,hδ,hm,?_⟩
  intro u a hu
  obtain ⟨x,hx,hx'⟩ := hu.cap.norm_max hR
  obtain ⟨hdx,hmx⟩ := hb u a hu x hx hx'
  have hm' : ∀ y ∈ disk n R, u y ≤ M := fun y hy => (hx' y hy).trans hmx
  have hg : ∀ y ∈ disk n R, ‖gradient u y‖ ≤ M/R :=
    fun _ hy => (le_div_iff₀ hR).mpr (hu.cap.grad_bound hn hR hm' hy)
  exact ⟨he u hu.cap hg (fun _ hy => hu.md_upper hh hkn hm hm' hy) x hx
    (fun _ hy => hu.md_patch hn hR hkn hl hd hd' hx hx' hdx hy),hm',hg⟩

theorem uniform_height (hn : 0 < n) (hR : 0 < R) (hk : 1 ≤ k) (hkn : k ≤ n) (hp : p < k+1)
    (hl : 0 < l) (hh : 0 < h) :
    ∃ δ M : ℝ, 0 < δ ∧ 1 ≤ M ∧ ∀ (u φ : E n → ℝ) (q : ℝ), Solves R k q φ u →
      Between R l h φ → 1 ≤ q → q ≤ p →
      δ ≤ u 0 ∧ (∀ x ∈ disk n R, u x ≤ M) ∧ (∀ x ∈ disk n R, ‖gradient u x‖ ≤ M/R) := by
  obtain ⟨L,H,hL,hH,he⟩ := growth_of_data hR hkn p hl hh
  obtain ⟨δ,M,hδ,hm,hb⟩ := growth_height hn hR hk hkn (show p-1 < k by linarith) hL hH
  exact ⟨δ,M,hδ,hm,fun u φ q hu hφ hq hq' => hb u _ (he u φ q hu hφ hq hq')⟩

/-- Theorems 3.4 and 3.11. The height bound covers arbitrary positive supports. -/
theorem noncollapse (hθ : Acute θ) (hk : 1 ≤ k) (hkn : k ≤ n) (hp : p < k+1)
    (hl : 0 < l) (hh : 0 < h) :
    ∃ δ M : ℝ, 0 < δ ∧ 1 < M ∧ ∀ (u φ : E n → ℝ) (q : ℝ),
      Solves (Real.tan θ) k q φ u → Between (Real.tan θ) l h φ → 1 ≤ q → q ≤ p →
      IsGreatest (Prod.snd '' surface (Real.tan θ) u) (u 0) ∧ δ ≤ u 0 ∧
        (EvenOn (Real.tan θ) u → Between (Real.tan θ) (δ * Real.cos θ) M (support u)) := by
  have hn : 0 < n := by omega
  obtain ⟨δ,M,hδ,hm,hb⟩ := uniform_height hn hθ.tan_pos hk hkn hp hl hh
  refine ⟨δ,M+1,hδ,by linarith,?_⟩
  intro u φ q hu hφ hq hq'
  obtain ⟨h₁,h₂,_⟩ := hb u φ q hu hφ hq hq'
  refine ⟨hu.cap.top hθ.tan_pos,h₁,fun he x hx => ⟨?_,?_⟩⟩
  · rw [← Real.inv_sqrt_one_add_tan_sq hθ.cos_pos,← div_eq_mul_inv]
    exact div_le_div₀ (hu.pos _ hx).le (h₁.trans (hu.cap.pole_min he hx)) (w_pos x) (w_le hx)
  · exact (div_le_self (hu.pos _ hx).le (one_le_w x)).trans ((h₂ _ hx).trans (by linarith))


end CapillaryLp

