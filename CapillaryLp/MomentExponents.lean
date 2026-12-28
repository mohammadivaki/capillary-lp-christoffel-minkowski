import CapillaryLp.Maclaurin

/-! # The Maclaurin inequality and the moment exponents in Lemma 3.1 -/
noncomputable section

open Set

namespace CapillaryLp.Wide

variable {n k : ℕ} {p Q : ℝ}

def fraction (k : ℕ) := ((k-1:ℕ):ℝ) / k
def alpha (k : ℕ) (Q : ℝ) := 1 + fraction k * (Q-1)
def maclaurinFactor (n k : ℕ) := (n.choose (k-1):ℝ) * (n.choose k:ℝ) ^ (-fraction k)

theorem fraction_nonneg (k : ℕ) : 0 ≤ fraction k := by unfold fraction; positivity

theorem maclaurinFactor_pos (hkn : k ≤ n) : 0 < maclaurinFactor n k := by
  have hc : 0 < (n.choose k:ℝ) := by exact_mod_cast Nat.choose_pos hkn
  have hc' : 0 < (n.choose (k-1):ℝ) := by exact_mod_cast Nat.choose_pos (show k-1 ≤ n by omega)
  unfold maclaurinFactor
  positivity

theorem normalized_maclaurin {A B : Mat n} (ha : A.PosDef) (hb : B.PosDef)
    (hk : 1 ≤ k) (hkn : k ≤ n) :
    (md k A B / B.det) ^ fraction k ≤ md (k-1) A B / B.det := by
  have hm := md_maclaurin ha hb hk hkn (show k-1 ≤ k by omega)
  rw [show k-(k-1) = 1 by omega,pow_one] at hm
  have hd := hb.det_pos
  have hp := md_pos ha hb k
  have hc : 0 < (k:ℝ) := by exact_mod_cast (show 0 < k by omega)
  apply le_of_pow_le_pow_left₀ (show k ≠ 0 by omega) (div_pos (md_pos ha hb _) hd).le
  rw [← Real.rpow_mul_natCast (by positivity),fraction,div_mul_cancel₀ _ hc.ne',
    Real.rpow_natCast,div_pow,div_pow,div_le_div_iff₀ (by positivity) (by positivity)]
  have he := mul_le_mul_of_nonneg_right hm (pow_nonneg hd.le (k-1))
  rw [show B.det^k = B.det * B.det^(k-1) by rw [← pow_succ',Nat.sub_add_cancel hk]]
  exact le_trans (le_of_eq (by ring)) he

def powerBound (k : ℕ) (p : ℝ) := k * (p-1) / (k+1-p:ℝ)

theorem power_gap (hk : 1 ≤ k) (p : ℝ) :
    alpha k p - (p-1) = ((k:ℝ)+1-p)/k := by
  have hc : 0 < (k:ℝ) := by exact_mod_cast (show 0 < k by omega)
  rw [alpha,fraction,Nat.cast_sub hk,Nat.cast_one]
  field_simp
  ring

theorem powers (hk : 1 ≤ k) (hp : p < k+1) (hq : Q ∈ Icc 1 p) :
    1 ≤ alpha k Q ∧ Q-1 < alpha k Q ∧ alpha k Q ≤ k ∧
      (Q-1)/(alpha k Q - (Q-1)) ≤ powerBound k p := by
  have hc : 0 < (k:ℝ) := by exact_mod_cast (show 0 < k by omega)
  have he := sub_pos.mpr (hq.2.trans_lt hp)
  have hl := sub_nonneg.mpr hq.1
  refine ⟨le_add_of_nonneg_right (mul_nonneg (fraction_nonneg _) hl),
    sub_pos.mp (by rw [power_gap hk]; exact div_pos he hc),?_,?_⟩
  · have ht := mul_le_mul_of_nonneg_left (show Q-1 ≤ k by linarith) (fraction_nonneg k)
    rw [fraction,div_mul_cancel₀ _ hc.ne',Nat.cast_sub hk,Nat.cast_one] at ht
    unfold alpha fraction
    rw [Nat.cast_sub hk,Nat.cast_one]
    linarith
  · rw [power_gap hk,div_div_eq_mul_div,mul_comm (Q-1),powerBound]
    exact div_le_div₀ (mul_nonneg hc.le (sub_nonneg.mpr (hq.1.trans hq.2)))
      (mul_le_mul_of_nonneg_left (sub_le_sub_right hq.2 1) hc.le)
      (sub_pos.mpr hp) (sub_le_sub_left hq.2 _)

end CapillaryLp.Wide
