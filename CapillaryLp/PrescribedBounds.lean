import CapillaryLp.Growth

/-! # Conversion of the bounds on the datum into bounds on the mixed Hessian -/
noncomputable section

open Set Metric Filter Topology
open scoped RealInnerProductSpace ContDiff

namespace CapillaryLp

variable {n : ℕ} {R : ℝ} {u v : E n → ℝ} {x y : E n}

variable {p q l h : ℝ} {k : ℕ} {φ : E n → ℝ}

def Between (R l h : ℝ) (φ : E n → ℝ) : Prop := ∀ x ∈ disk n R, l ≤ φ x ∧ φ x ≤ h

theorem det_w_cont (n : ℕ) (R : ℝ) :
    ContinuousOn (fun x : E n => (Hess w x).det) (disk n R) :=
  continuous_id.matrix_det.comp_continuousOn (w_reg n R).Hess_cont

theorem weight_bounds (hR : 0 < R) (hk : k ≤ n) (p : ℝ) (hl : 0 < l) (hh : 0 < h) :
    ∃ L H : ℝ, 0 < L ∧ 0 < H ∧ ∀ (φ : E n → ℝ) (q : ℝ), Between R l h φ →
      1 ≤ q → q ≤ p → Between R L H (weight k (q-1) φ) := by
  obtain ⟨c,hc,_,hc'⟩ := cont_lower hR (det_w_cont n R) (fun x _ => (Hess_w_pos x).det_pos)
  obtain ⟨C,hC,hC'⟩ := cont_bounded (det_w_cont n R)
  have hc0 := zero_lt_one.trans_le hC
  have hn : 0 < (n.choose k : ℝ) := by exact_mod_cast Nat.choose_pos hk
  let W := Real.sqrt (1+R^2)
  have hw : 0 < W := by unfold W; positivity
  refine ⟨c*l/((n.choose k:ℝ)*W^(p-1)),C*h/(n.choose k:ℝ),by positivity,by positivity,?_⟩
  intro φ q hφ hq hq' x hx
  obtain ⟨h₁,h₂⟩ := hφ _ hx
  have hw₁ : 1 ≤ w x ^ (q-1) := Real.one_le_rpow (one_le_w _) (by linarith)
  have hw₂ : w x ^ (q-1) ≤ W ^ (p-1) := (Real.rpow_le_rpow (w_pos x).le (w_le hx)
    (show 0 ≤ q-1 by linarith)).trans
      (Real.rpow_le_rpow_of_exponent_le ((one_le_w _).trans (w_le hx)) (by linarith))
  have hd := (Hess_w_pos x).det_pos
  have hp := hl.trans_le h₁
  have hwp := w_pos x
  exact ⟨div_le_div₀ (mul_pos hd hp).le (mul_le_mul (hc' x hx) h₁ hl.le hd.le)
    (by positivity) (mul_le_mul_of_nonneg_left hw₂ hn.le),
    div_le_div₀ (by positivity) (mul_le_mul (hC' x hx) h₂ hp.le hc0.le) hn
      (le_mul_of_one_le_right hn.le hw₁)⟩

theorem growth_of_data (hR : 0 < R) (hk : k ≤ n) (p : ℝ) (hl : 0 < l) (hh : 0 < h) :
    ∃ L H : ℝ, 0 < L ∧ 0 < H ∧ ∀ (u φ : E n → ℝ) (q : ℝ), Solves R k q φ u →
      Between R l h φ → 1 ≤ q → q ≤ p → Growth R k (p-1) L H (q-1) u := by
  obtain ⟨L,H,hL,hH,he⟩ := weight_bounds hR hk p hl hh
  refine ⟨L,H,hL,hH,?_⟩
  intro u φ q hu hφ hq hq'
  have hb (x : E n) (hx : x ∈ disk n R) :
      L ≤ area k u x / u x^(q-1) ∧ area k u x / u x^(q-1) ≤ H := by
    rw [hu.density hk hx]
    exact he φ q hφ hq hq' x hx
  exact ⟨hu.cap,hu.pos,by linarith,by linarith,
    fun x hx => (le_div_iff₀ (Real.rpow_pos_of_pos (hu.pos _ hx) _)).mp (hb _ hx).1,
    fun x hx => (div_le_iff₀ (Real.rpow_pos_of_pos (hu.pos _ hx) _)).mp (hb _ hx).2⟩

theorem uniform_maximum (hn : 0 < n) (hR : 0 < R) (hk : k ≤ n) (hp : p < k+1)
    (hl : 0 < l) (hh : 0 < h) :
    ∃ d M : ℝ, 0 < d ∧ d ≤ 1 ∧ 1 ≤ M ∧ ∀ (u φ : E n → ℝ) (q : ℝ), Solves R k q φ u →
      Between R l h φ → 1 ≤ q → q ≤ p →
      (∃ x ∈ disk n R, d ≤ u x) ∧ (∀ x ∈ disk n R, u x ≤ M) := by
  obtain ⟨L,H,hL,hH,he⟩ := growth_of_data hR hk p hl hh
  obtain ⟨d,M,hd,hd',hm,hb⟩ := growth_maximum hn hR hk (show p-1 < k by linarith) hL hH
  refine ⟨d,M,hd,hd',hm,?_⟩
  intro u φ q hu hφ hq hq'
  obtain ⟨x,hx,hx'⟩ := hu.cap.norm_max hR
  obtain ⟨h₁,h₂⟩ := hb u _ (he u φ q hu hφ hq hq') x hx hx'
  exact ⟨⟨x,hx,h₁⟩,fun y hy => (hx' y hy).trans h₂⟩

/-- Lemma 3.1, with a simultaneous lower bound for the maximum. -/
theorem lemma_3_1 (hn : 0 < n) (hR : 0 < R) (hk : k ≤ n) (hp : p < k+1)
    (hl : 0 < l) (hh : 0 < h) :
    ∃ d M : ℝ, 0 < d ∧ 1 < M ∧ ∀ (u φ : E n → ℝ) (q : ℝ), Solves R k q φ u →
      Between R l h φ → 1 ≤ q → q ≤ p →
      (∃ x ∈ disk n R, d ≤ support u x) ∧ (∀ x ∈ disk n R, support u x ≤ M) := by
  obtain ⟨d,M,hd,_,hm,hb⟩ := uniform_maximum hn hR hk hp hl hh
  refine ⟨d/Real.sqrt (1+R^2),M+1,by positivity,by linarith,?_⟩
  intro u φ q hu hφ hq hq'
  obtain ⟨⟨x,hx,hx'⟩,he⟩ := hb u φ q hu hφ hq hq'
  refine ⟨⟨x,hx,div_le_div₀ (hu.pos _ hx).le hx' (w_pos x) (w_le hx)⟩,?_⟩
  intro y hy
  exact (div_le_self (hu.pos _ hy).le (one_le_w y)).trans ((he _ hy).trans (by linarith))


end CapillaryLp

