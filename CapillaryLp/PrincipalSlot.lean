import CapillaryLp.MatrixAction

/-! # The mixed derivative in a principal direction -/
noncomputable section

open Set Metric Filter Topology
open scoped RealInnerProductSpace ContDiff

namespace CapillaryLp

variable {n : ℕ} {R : ℝ} {u v : E n → ℝ} {x y : E n}

open Matrix
open scoped Matrix.Norms.Elementwise

variable {k : ℕ} {H P Y Z : Mat n} {a b : E n}

theorem slot_next (hkn : k < n) (H P Y : Mat n) :
    slot (n-k) P H Y = slot (k+1) H P Y := by
  let i : Fin n := ⟨k,hkn⟩
  rw [← slot_last hkn.le H P Y (i := i) le_rfl,← slot_at hkn H P Y (i := i)
    (show i.val < k+1 from Nat.lt_succ_self _)]
  refine congrArg mixedDiscriminant (funext fun j => ?_)
  by_cases hj : j = i
  · simp [hj]
  have hne : j.val ≠ k := fun he => hj (Fin.ext he)
  simp only [Function.update_of_ne hj,copies]
  split <;> split <;> first | rfl | omega

theorem symOuter_smul (t : ℝ) (x y : E n) : symOuter (t • x) y = t • symOuter x y :=
  by simp [symOuter,outer,smul_vecMulVec,vecMulVec_smul,smul_add]

theorem slot_cross (hk : k ≤ n) (hh : H.IsHermitian) (hp : P.IsHermitian)
    {t : ℝ} (he : act H a = t • act P a) (hb : ⟪b,a⟫ = 0) :
    slot k H P (symOuter (act P a) b) = 0 ∨ k = 0 := by
  induction k with
  | zero => exact Or.inr rfl
  | succ k ih =>
    have hd := md_outer (by omega : k ≤ n) hh hp a b
    rw [slot_next (by omega : k < n),he,symOuter_smul,map_smul,smul_eq_mul,hb] at hd
    have hz : (k:ℝ) * (t * slot k H P (symOuter (act P a) b)) = 0 := by
      rcases ih (by omega) with hz|hz <;> simp [hz]
    rw [hz,zero_add,mul_zero,zero_mul,mul_eq_zero] at hd
    exact Or.inl (hd.resolve_left (by exact_mod_cast (show n-k ≠ 0 by omega)))

end CapillaryLp
