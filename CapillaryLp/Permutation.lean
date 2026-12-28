import CapillaryLp.Binomial

/-! # Permutations of the arguments of a symmetric form -/
noncomputable section

open Set Metric Filter Topology
open scoped RealInnerProductSpace ContDiff

namespace CapillaryLp

variable {n : ℕ} {R : ℝ} {u v : E n → ℝ} {x y : E n}

variable {A : Type*}

def shift (σ : Equiv.Perm (Fin n)) : Equiv.Perm (Fin (n+1)) where
  toFun := Fin.cons 0 (fun i => (σ i).succ)
  invFun := Fin.cons 0 (fun i => (σ.symm i).succ)
  left_inv := by intro i; cases i using Fin.cases <;> simp
  right_inv := by intro i; cases i using Fin.cases <;> simp

theorem cons_comp (a : A) (X : Fin n → A) (σ : Equiv.Perm (Fin n)) :
    Fin.cons a (X ∘ σ) = (Fin.cons a X : Fin (n+1) → A) ∘ shift σ := by
  funext i
  cases i using Fin.cases <;> simp [shift]

theorem cons_symm {F : (Fin (n+1) → A) → ℝ}
    (hs : ∀ X (σ : Equiv.Perm (Fin (n+1))), F (X ∘ σ) = F X)
    (a : A) (X : Fin n → A) (σ : Equiv.Perm (Fin n)) :
    F (Fin.cons a (X ∘ σ)) = F (Fin.cons a X) := by
  rw [cons_comp,hs]

theorem cons_swap {F : (Fin (n+2) → A) → ℝ}
    (hs : ∀ X (σ : Equiv.Perm (Fin (n+2))), F (X ∘ σ) = F X)
    (a b : A) (X : Fin n → A) :
    F (Fin.cons a (Fin.cons b X)) = F (Fin.cons b (Fin.cons a X)) := by
  rw [← hs (Fin.cons b (Fin.cons a X)) (Equiv.swap 0 1)]
  refine congrArg F (funext fun i => ?_)
  cases i using Fin.cases with
  | zero => simp
  | succ i =>
    cases i using Fin.cases with
    | zero => simp
    | succ i =>
      have hi : i.succ.succ ≠ 1 := fun h => Fin.succ_ne_zero i
        (Fin.succ_injective _ (show i.succ.succ = (0:Fin (n+1)).succ from h))
      simp [Equiv.swap_apply_of_ne_of_ne (Fin.succ_ne_zero _) hi]

theorem copies_rev {F : (Fin n → A) → ℝ}
    (hs : ∀ X (σ : Equiv.Perm (Fin n)), F (X ∘ σ) = F X)
    (k : ℕ) (hk : k ≤ n) (a b : A) : F (copies n k a b) = F (copies n (n-k) b a) := by
  rw [← hs (copies n (n-k) b a) (Fin.revPerm)]
  refine congrArg F (funext fun i => ?_)
  simp only [Function.comp_apply,copies,Fin.revPerm_apply,Fin.val_rev]
  split <;> split <;> first | rfl | omega


end CapillaryLp

