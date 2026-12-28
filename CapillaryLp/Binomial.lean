import CapillaryLp.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Logic.Equiv.Fintype

/-! # Two arguments in a symmetric multilinear form -/

noncomputable section

open Finset Function

namespace CapillaryLp

variable {n : ℕ} {A : Type*}

/-- k copies of a and n − k copies of b. -/
def copies (n k : ℕ) (a b : A) (i : Fin n) : A := if i.val < k then a else b

@[simp] theorem copies_zero (n : ℕ) (a b : A) : copies n 0 a b = fun _ => b := by
  funext i; simp [copies]

@[simp] theorem copies_full (n : ℕ) (a b : A) : copies n n a b = fun _ => a := by
  funext i; simp [copies]

@[simp] theorem copies_self (n k : ℕ) (a : A) : copies n k a a = fun _ => a := by
  funext i; simp [copies]

theorem copies_succ (n k : ℕ) (a b : A) :
    copies (n+1) (k+1) a b = Fin.cons a (copies n k a b) := by
  funext i
  cases i using Fin.cases <;> simp [copies]

theorem exists_perm_mem {s t : Finset (Fin n)} (h : s.card = t.card) :
    ∃ σ : Equiv.Perm (Fin n), ∀ i, σ i ∈ t ↔ i ∈ s := by
  let e : {i // i ∈ s} ≃ {i // i ∈ t} := Finset.equivOfCardEq h
  let f : {i // i ∉ s} ≃ {i // i ∉ t} := Fintype.equivOfCardEq
    (by rw [Fintype.card_subtype_compl,Fintype.card_subtype_compl]; simp [h])
  refine ⟨Equiv.subtypeCongr e f,fun i => ?_⟩
  by_cases hi : i ∈ s
  · simp [Equiv.subtypeCongr,Equiv.sumCompl_symm_apply_of_pos hi,hi]
  · simp [Equiv.subtypeCongr,Equiv.sumCompl_symm_apply_of_neg hi,hi]
    exact (f ⟨i,hi⟩).property

theorem card_initial {k : ℕ} (hk : k ≤ n) :
    (univ.filter fun i : Fin n => i.val < k).card = k := by
  conv_rhs => rw [← card_range k]
  exact card_bij (fun i _ => i.val)
    (fun _ hi => mem_range.mpr (mem_filter.mp hi).2) (fun _ _ _ _ h => Fin.ext h)
    (fun m hm => ⟨⟨m,lt_of_lt_of_le (mem_range.mp hm) hk⟩,
      mem_filter.mpr ⟨mem_univ _,mem_range.mp hm⟩,rfl⟩)

theorem eq_copies {F : (Fin n → A) → ℝ}
    (hs : ∀ X (σ : Equiv.Perm (Fin n)), F (X ∘ σ) = F X)
    (s : Finset (Fin n)) (a b : A) :
    F (fun i => if i ∈ s then a else b) = F (copies n s.card a b) := by
  have hle : s.card ≤ n := by simpa using card_le_univ s
  obtain ⟨σ,hσ⟩ := exists_perm_mem (card_initial hle).symm
  rw [← hs (copies n s.card a b) σ]
  simp only [mem_filter, mem_univ, true_and] at hσ
  exact congrArg F (funext fun i => by simp [copies,hσ])

theorem expand_subset {F : (Fin n → A) → ℝ} {a b d : A} {t : ℝ}
    (ha : ∀ X i, F (update X i d) = F (update X i b) + t * F (update X i a))
    (S : Finset (Fin n)) (X : Fin n → A) :
    F (fun i => if i ∈ S then d else X i) = ∑ T ∈ S.powerset, t ^ T.card *
      F (fun i => if i ∈ T then a else if i ∈ S then b else X i) := by
  induction S using Finset.induction_on generalizing X with
  | empty => simp
  | insert j S hj ih =>
    let Y (z : A) (i : Fin n) := if i ∈ S then d else update X j z i
    have hu (z : A) : Y z = update (fun i => if i ∈ S then d else X i) j z := by
      funext i
      by_cases hi : i = j
      · simp [Y,hi,hj]
      · simp [Y,update_of_ne hi]
    have he : (fun i => if i ∈ insert j S then d else X i) = Y d := by
      funext i
      by_cases hi : i = j
      · simp [Y,hi]
      · simp [Y,hi]
    rw [he,hu,ha,← hu,← hu]
    unfold Y
    rw [ih,ih, sum_powerset_insert hj, Finset.mul_sum]
    congr 1
    · refine sum_congr rfl fun T hT => ?_
      congr 2
      funext i
      by_cases hi : i = j <;> simp [hi]
    · refine sum_congr rfl fun T hT => ?_
      have hj' : j ∉ T := fun h => hj (mem_powerset.mp hT h)
      rw [card_insert_of_notMem hj',pow_succ',mul_assoc]
      congr 3
      funext i
      by_cases hi : i = j
      · simp [hi,hj,hj']
      · simp [hi]

theorem binomial {F : (Fin n → A) → ℝ} {a b d : A} {t : ℝ}
    (hs : ∀ X (σ : Equiv.Perm (Fin n)), F (X ∘ σ) = F X)
    (ha : ∀ X i, F (update X i d) = F (update X i b) + t * F (update X i a)) :
    F (fun _ => d) = ∑ k ∈ range (n+1), (n.choose k : ℝ) *
      F (copies n k a b) * t ^ k := by
  have h := expand_subset ha univ (fun _ => b)
  simp only [mem_univ,ite_true] at h
  rw [h]
  simp_rw [eq_copies hs]
  rw [sum_powerset_apply_card (x := univ) (fun k => t ^ k * F (copies n k a b)),
    card_univ,Fintype.card_fin]
  exact sum_congr rfl fun k _ => by rw [nsmul_eq_mul]; ring

open Polynomial in
theorem coeff_unique {a b : ℕ → ℝ}
    (he : ∀ t : ℝ, 0 < t → ∑ j ∈ range (n+1), a j * t^j =
      ∑ j ∈ range (n+1), b j * t^j) {k : ℕ} (hk : k ≤ n) : a k = b k := by
  let P (f : ℕ → ℝ) : ℝ[X] := ∑ j ∈ range (n+1), C (f j) * X^j
  have h : P a = P b := by
    refine Polynomial.eq_of_infinite_eval_eq _ _ ((Set.Ioi_infinite 0).mono ?_)
    intro t ht
    simpa [P,eval_finsetSum] using he t ht
  have hc (f : ℕ → ℝ) : (P f).coeff k = f k := by
    simp [P,mem_range.mpr (Nat.lt_succ_of_le hk)]
  rw [← hc a,h,hc]

end CapillaryLp

