import CapillaryLp.Ellipticity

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
  congrArg (fun L : E n →L[ℝ] Mat n => L y) (map_smul (symTensor n) t x)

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

theorem lin_cross (hk : 1 ≤ k) (hkn : k ≤ n) (hh : H.IsHermitian) (hp : 0 < scaledSigma k x H)
    {t : ℝ} (he : act H a = t • act (Hess w x) a) (hb : ⟪b,a⟫ = 0) :
    lin k x H (symOuter (act (Hess w x) a) b) = 0 := by
  have he' : act H a = (t / w x) • act (flatMetric x) a := by
    rw [flatMetric,act_smul,smul_smul,div_mul_cancel₀ _ (w_pos x).ne',he]
  have hl := (slot_cross hkn hh (flatMetric_pos x).isHermitian he' hb).resolve_right (by omega)
  rw [show act (flatMetric x) a = w x • act (Hess w x) a from act_smul _ _ _,
    symOuter_smul,map_smul,smul_eq_mul,mul_eq_zero] at hl
  rw [lin_eq hk hkn hp,hl.resolve_left (w_pos x).ne',mul_zero]

end CapillaryLp

