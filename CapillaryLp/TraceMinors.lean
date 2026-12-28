import CapillaryLp.TraceMetric
import CapillaryLp.PrincipalSlot

/-! # Newton's inequalities with the conormal direction omitted -/
noncomputable section

open Matrix Function
open scoped Matrix.Norms.Elementwise

namespace CapillaryLp.TraceEstimate

variable {n k j : ℕ} {H P Y : Mat n} {c r : ℝ}

/-- The last argument of the mixed discriminant is fixed. -/
theorem minor_eq (hj : j < n) (H P Y : Mat n) :
    mixedDiscriminant (triple n (n-1) j H P Y) = slot (j+1) H P Y := by
  let i : Fin n := ⟨n-1,by omega⟩
  rw [← slot_next hj,← slot_last hj.le H P Y (i:=i) (by simp [i]; omega)]
  refine congrArg mixedDiscriminant (funext fun l => ?_)
  by_cases hl : l = i
  · rw [hl,update_self]
    simp [triple,i,show ¬ n-1 < j by omega]
  have hi : l.val < n-1 := by
    have : l.val ≠ n-1 := fun e => hl (Fin.ext e)
    omega
  simp [update_of_ne hl,triple,copies,hi]

theorem minor_newton (hh : H.PosDef) (hp : P.PosDef) (hy : Y.PosSemidef)
    (hj : 1 ≤ j) (hn : j+1 < n) :
    slot j H P Y * slot (j+2) H P Y ≤ slot (j+1) H P Y ^ 2 := by
  have ht := md_triple (Nat.sub_le n 1) hj (by omega)
    hh.posSemidef hp.posSemidef hy
  rwa [minor_eq (by omega : j-1 < n),minor_eq hn,minor_eq (by omega : j < n),
    Nat.sub_add_cancel hj] at ht

theorem minor_pos (hh : H.PosDef) (hp : P.PosDef) (hy : Y.PosSemidef)
    (h₁ : (n:ℝ) * slot 1 H P Y = P.det)
    (he : ∀ j : ℕ, 1 ≤ j → j ≤ n →
      j * r * slot j H P Y + ((n-j:ℕ):ℝ) * slot (n-j) P H Y = md j H P)
    (hj : j < n) : 0 < slot (j+1) H P Y := by
  induction j with
  | zero =>
    exact pos_of_mul_pos_right (h₁.symm ▸ hp.det_pos : 0 < (n:ℝ) * slot 1 H P Y)
      (Nat.cast_nonneg _)
  | succ j ih =>
    have hp' := ih (by omega)
    by_contra! h
    have hz := le_antisymm h (slot_nn hh.posSemidef hp.posSemidef hy _)
    have ht := he (j+2) (by omega) hj
    rw [hz,mul_zero,zero_add] at ht
    have ht' := md_pos hh hp (j+2)
    rw [← ht] at ht'
    by_cases hj' : j+2 = n
    · simp [hj'] at ht'
    have hlt : j+2 < n := by omega
    rw [slot_next hlt] at ht'
    have hs := pos_of_mul_pos_right ht' (Nat.cast_nonneg _)
    have hn := minor_newton hh hp hy (by omega : 1 ≤ j+1) hlt
    rw [hz,zero_pow (by decide : 2 ≠ 0)] at hn
    exact (mul_pos hp' hs).not_ge hn

/-- Maclaurin's inequality for the minors obtained by omitting one direction. -/
theorem minor_maclaurin (hk : 2 ≤ k) (hkn : k < n)
    (hh : H.PosDef) (hp : P.PosDef) (hy : Y.PosSemidef)
    (h₁ : (n:ℝ) * slot 1 H P Y = P.det)
    (he : ∀ j : ℕ, 1 ≤ j → j ≤ n →
      j * r * slot j H P Y + ((n-j:ℕ):ℝ) * slot (n-j) P H Y = md j H P) :
    slot 1 H P Y * slot (k+1) H P Y ^ (k-1) ≤ slot k H P Y ^ k := by
  let a := fun i : Fin (k+1) => slot (i.val+1) H P Y
  have hpos (i : Fin (k+1)) : 0 < a i := minor_pos hh hp hy h₁ he (by omega : i.val < n)
  have ht := ConvexBody.pow_ge_mul_pow_of_log_concave (by omega : 1 ≤ k)
    hpos (fun j hj hj' => by
      dsimp [a]
      rw [Nat.sub_add_cancel hj]
      exact minor_newton hh hp hy hj (by omega)) (k-1) (Nat.sub_le _ _)
  simpa only [a,Fin.val_zero,Nat.sub_add_cancel (by omega : 1 ≤ k),
    show k-(k-1) = 1 by omega,pow_one] using ht

theorem minor_bound (hk : 2 ≤ k) (hkn : k ≤ n)
    (hh : H.PosDef) (hp : P.PosDef) (hy : Y.PosSemidef) (hc : 1 ≤ c) (hr : 0 ≤ r)
    (hs : md k H P ≤ c * P.det) (h₁ : (n:ℝ) * slot 1 H P Y = P.det)
    (he : ∀ j : ℕ, 1 ≤ j → j ≤ n →
      j * r * slot j H P Y + ((n-j:ℕ):ℝ) * slot (n-j) P H Y = md j H P) :
    md k H P ≤ (k * r + n * c) * slot k H P Y := by
  have hc' : 0 ≤ c := zero_le_one.trans hc
  have hpos := minor_pos hh hp hy h₁ he (by omega : k-1 < n)
  rw [Nat.sub_add_cancel (by omega : 1 ≤ k)] at hpos
  rw [add_mul]
  by_cases h : slot 1 H P Y ≤ slot k H P Y
  · refine hs.trans (le_add_of_nonneg_of_le (by positivity) ?_)
    rw [← h₁,← mul_assoc,mul_comm c]
    exact mul_le_mul_of_nonneg_left h (by positivity)
  rw [← he k (by omega) hkn]
  apply add_le_add_right
  rcases hkn.eq_or_lt with rfl|hlt
  · simp only [Nat.sub_self,Nat.cast_zero,zero_mul]
    positivity
  have ht := minor_maclaurin hk hlt hh hp hy h₁ he
  have hle : slot (k+1) H P Y ≤ slot k H P Y := by
    apply le_of_pow_le_pow_left₀ (by omega : k-1 ≠ 0) hpos.le
    apply le_of_mul_le_mul_left _ (hpos.trans (lt_of_not_ge h))
    refine ht.trans ?_
    have heq : slot k H P Y ^ k = slot k H P Y * slot k H P Y ^ (k-1) := by
      rw [← pow_succ',Nat.sub_add_cancel (by omega : 1 ≤ k)]
    rw [heq]
    exact mul_le_mul_of_nonneg_right (le_of_not_ge h) (by positivity)
  rw [slot_next hlt]
  exact mul_le_mul ((Nat.cast_le.mpr (Nat.sub_le n k)).trans (le_mul_of_one_le_right
    (Nat.cast_nonneg _) hc)) hle (slot_nn hh.posSemidef hp.posSemidef hy _) (by positivity)

end CapillaryLp.TraceEstimate
