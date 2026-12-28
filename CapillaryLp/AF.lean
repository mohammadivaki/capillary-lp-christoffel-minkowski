import CapillaryLp.Solid
import CapillaryLp.Permutation
import PaperLib.Geometry.Convex.MixedVolume.AleksandrovFenchel

/-! # The Aleksandrov–Fenchel inequality with a fixed tail of arguments -/
noncomputable section

open Set Metric Filter Topology
open scoped RealInnerProductSpace ContDiff

namespace CapillaryLp

variable {n : ℕ} {R : ℝ} {u v : E n → ℝ} {x y : E n}

open ConvexBody Function

variable {m j : ℕ} {D : Type*}

theorem perm_two [DecidableEq D] {a b x y : D} (hab : a ≠ b) (hxy : x ≠ y) :
    ∃ σ : Equiv.Perm D, σ a = x ∧ σ b = y := by
  let e := Equiv.swap a x
  have he : e a = x := Equiv.swap_apply_left a x
  have h : x ≠ e b := he ▸ e.injective.ne hab
  exact ⟨e.trans (Equiv.swap (e b) y),by
    simp only [Equiv.trans_apply,he,Equiv.swap_apply_of_ne_of_ne h hxy],
    Equiv.swap_apply_left _ _⟩

def triple (n m j : ℕ) (A B C : D) (i : Fin n) : D :=
  if i.val < j then A else if i.val < m then B else C

@[simp] theorem triple_zero (n m : ℕ) (A B C : D) :
    triple n m 0 A B C = copies n m B C := by funext i; simp [triple,copies]

@[simp] theorem triple_full (n m : ℕ) (A B C : D) :
    triple n m m A B C = copies n m A C := by funext i; by_cases h : i.val < m <;> simp [triple,copies,h]

theorem triple_succ (n m j : ℕ) (A B C : D) :
    triple (n+1) (m+1) (j+1) A B C = Fin.cons A (triple n m j A B C) := by
  funext i
  cases i using Fin.cases <;> simp [triple]

theorem triple_step (hm : m ≤ n) (hj : 1 ≤ j) (hj' : j+1 ≤ m)
    (A B C : D) :
    ∃ (σ : Equiv.Perm (Fin n)) (X : Fin n → D),
      triple n m (j-1) A B C ∘ σ = update (update X ⟨0,by omega⟩ B) ⟨1,by omega⟩ B ∧
      triple n m j A B C ∘ σ = update (update X ⟨0,by omega⟩ A) ⟨1,by omega⟩ B ∧
      triple n m (j+1) A B C ∘ σ = update (update X ⟨0,by omega⟩ A) ⟨1,by omega⟩ A := by
  let a : Fin n := ⟨0,by omega⟩
  let b : Fin n := ⟨1,by omega⟩
  let x : Fin n := ⟨j-1,by omega⟩
  let y : Fin n := ⟨j,by omega⟩
  have hab : a ≠ b := by simp [a,b]
  obtain ⟨σ,ha,hb⟩ := perm_two hab (show x ≠ y by simp [x,y]; omega)
  let X := triple n m j A B C ∘ σ
  have h (r : ℕ) (hr : j-1 ≤ r) (hr' : r ≤ j+1) :
      triple n m r A B C ∘ σ =
        update (update X a (if j-1 < r then A else B)) b (if j < r then A else B) := by
    funext i
    by_cases hia : i = a
    · simp [hia,update_of_ne hab,ha,triple,x,show j-1 < m by omega]
    by_cases hib : i = b
    · simp [hib,hb,triple,y,show j < m by omega]
    rw [update_of_ne hib,update_of_ne hia]
    have h1 : (σ i).val ≠ j-1 := fun e => hia (σ.injective ((Fin.ext e).trans ha.symm))
    have h2 : (σ i).val ≠ j := fun e => hib (σ.injective ((Fin.ext e).trans hb.symm))
    simp only [Function.comp_apply,X,triple,show (σ i).val < r ↔ (σ i).val < j by omega]
  exact ⟨σ,X,by simpa [show ¬ j < j-1 by omega] using h (j-1) le_rfl (by omega),
    by simpa [show j-1 < j by omega] using h j (by omega) (by omega),
    by simpa [show j-1 < j+1 by omega] using h (j+1) (by omega) le_rfl⟩

theorem af_triple (hm : m ≤ n) (hj : 1 ≤ j) (hj' : j+1 ≤ m) (A B C : Solid n) :
    mixedVolume (triple n m (j-1) A B C) * mixedVolume (triple n m (j+1) A B C) ≤
      mixedVolume (triple n m j A B C) ^ 2 := by
  obtain ⟨σ,X,h₁,h₂,h₃⟩ := triple_step hm hj hj' A B C
  have h := mixedVolume_update_sq_ge_mul (show 2 ≤ n by omega) A B X
  rw [← h₁,← h₂,← h₃,mixedVolume_comp_perm,mixedVolume_comp_perm,mixedVolume_comp_perm,
    mul_comm] at h
  exact h

theorem af_power {A B C : Solid (n+1)} (ha : (interior (A : Set (E (n+1)))).Nonempty)
    (hb : (interior (B : Set (E (n+1)))).Nonempty) (hc : (interior (C : Set (E (n+1)))).Nonempty)
    (hm : m ≤ n) :
    mixedVolume (Fin.cons B (copies n m B C)) ^ m *
      mixedVolume (Fin.cons A (copies n m A C)) ≤
      mixedVolume (Fin.cons A (copies n m B C)) ^ (m+1) := by
  let a (i : Fin (m+1+1)) := mixedVolume (triple (n+1) (m+1) i.val A B C)
  have hp (i : Fin (m+1+1)) : 0 < a i := by
    apply mixedVolume_pos_of_nonempty_interior
    intro l
    unfold triple
    split
    · exact ha
    split <;> assumption
  have h := pow_ge_mul_pow_of_log_concave (m := m+1) (by omega) hp
    (fun _ hj hj' => af_triple (by omega) hj hj' A B C) 1 (by omega)
  have he : triple (n+1) (m+1) 1 A B C = Fin.cons A (copies n m B C) := by
    rw [triple_succ n m 0,triple_zero]
  simpa only [a,Fin.val_zero,triple_zero,triple_full,Nat.add_sub_cancel,pow_one,
    copies_succ,he] using h


end CapillaryLp

