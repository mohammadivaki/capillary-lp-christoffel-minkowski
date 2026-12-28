import CapillaryLp.Permutation

/-! # Polarization on a convex cone -/
noncomputable section

open Set Metric Filter Topology
open scoped RealInnerProductSpace ContDiff

namespace CapillaryLp

variable {n : ℕ} {R : ℝ} {u v : E n → ℝ} {x y : E n}

open Finset Function

variable {A : Type*}

/-- A symmetric form on a cone is determined by its diagonal.
Only positive combinations are required. -/
theorem polarize (a₀ : A) (combine : A → A → (t : ℝ) → 0 < t → A)
    {F : (Fin n → A) → ℝ}
    (hs : ∀ X (σ : Equiv.Perm (Fin n)), F (X ∘ σ) = F X)
    (ha : ∀ a b t ht X i,
      F (update X i (combine b a t ht)) = F (update X i b) + t * F (update X i a))
    (hd : ∀ a, F (fun _ => a) = 0) (X : Fin n → A) : F X = 0 := by
  induction n with
  | zero =>
    rw [show X = fun _ => a₀ from funext fun i => Fin.elim0 i,hd]
  | succ n ih =>
    let a := X 0
    let G (Y : Fin n → A) := F (Fin.cons a Y)
    have hg (b : A) : G (fun _ => b) = 0 := by
      let f (k : ℕ) := ((n+1).choose k : ℝ) * F (copies (n+1) k a b)
      have he (t : ℝ) (ht : 0 < t) :
          ∑ j ∈ range (n+1+1), f j * t^j =
            ∑ j ∈ range (n+1+1), (0:ℝ) * t^j := by
        have h := binomial hs (ha a b t ht)
        rw [hd] at h
        exact h.symm.trans (by simp)
      have hl := coeff_unique (b := fun _ => 0) he (by omega : 1 ≤ n+1)
      simpa [f,copies_succ,G,show (n:ℝ)+1 ≠ 0 by positivity] using hl
    have hl : G (Fin.tail X) = 0 := by
      refine ih (cons_symm hs a) ?_ hg (Fin.tail X)
      intro b c t ht Y i
      unfold G
      rw [Fin.cons_update,ha,Fin.cons_update,Fin.cons_update]
    simpa [G,a] using hl


end CapillaryLp

