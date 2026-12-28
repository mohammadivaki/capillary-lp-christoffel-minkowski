import CapillaryLp.MixedEqualityCase

/-! # Equality in the inequality with repeated arguments -/
noncomputable section

open Set Metric Filter Topology
open scoped RealInnerProductSpace ContDiff

namespace CapillaryLp

variable {n : ℕ} {R : ℝ} {u v : E n → ℝ} {x y : E n}

open MeasureTheory ConvexBody Matrix

variable {g f l m U W : E n → ℝ} {a b c t : ℝ} {k : ℕ}

theorem log_concave_step {m : ℕ} (hm : 2 ≤ m) {a : Fin (m+1) → ℝ}
    (ha : ∀ i, 0 < a i)
    (h : ∀ j, 1 ≤ j → ∀ hj : j+1 ≤ m, a ⟨j-1,by omega⟩ * a ⟨j+1,by omega⟩ ≤
      a ⟨j,by omega⟩ ^ 2)
    (he : a 0 ^ (m-1) * a ⟨m,by omega⟩ = a ⟨1,by omega⟩ ^ m) :
    a 0 * a ⟨2,by omega⟩ = a ⟨1,by omega⟩ ^ 2 := by
  have hh := pow_ge_mul_pow_of_log_concave (m:=m) (by omega) ha h 2 hm
  refine le_antisymm (h 1 le_rfl hm)
    (le_of_pow_le_pow_left₀ (n:=m) (by omega) (mul_pos (ha _) (ha _)).le ?_)
  rw [← pow_mul,Nat.mul_comm, pow_mul,← he,mul_pow,mul_pow,← pow_mul,
    show (m-1)*2 = m+(m-2) by omega,pow_add,mul_assoc]
  exact mul_le_mul_of_nonneg_left hh (pow_pos (ha 0) _).le

theorem af_equality_step {A B C : Solid (n+2)}
    (ha : (interior (A : Set (E (n+2)))).Nonempty)
    (hb : (interior (B : Set (E (n+2)))).Nonempty)
    (hc : (interior (C : Set (E (n+2)))).Nonempty)
    (hk : k+1 ≤ n+1)
    (he : mixedVolume (Fin.cons A (copies (n+1) (k+1) A C)) ^ (k+1) *
      mixedVolume (Fin.cons B (copies (n+1) (k+1) B C)) =
      mixedVolume (Fin.cons B (copies (n+1) (k+1) A C)) ^ (k+2)) :
    mixedVolume (Fin.cons A (Fin.cons A (copies n k A C))) *
      mixedVolume (Fin.cons B (Fin.cons B (copies n k A C))) =
      mixedVolume (Fin.cons A (Fin.cons B (copies n k A C))) ^ 2 := by
  let a (i : Fin (k+2+1)) := mixedVolume (triple (n+2) (k+2) i.val B A C)
  have hp (i : Fin (k+2+1)) : 0 < a i := by
    apply mixedVolume_pos_of_nonempty_interior
    intro l
    unfold triple
    split
    · exact hb
    split <;> assumption
  have h₀ : a 0 = mixedVolume (Fin.cons A (copies (n+1) (k+1) A C)) := by
    simp only [a,Fin.val_zero,triple_zero,copies_succ]
  have h₁ : a ⟨1,by omega⟩ = mixedVolume (Fin.cons B (copies (n+1) (k+1) A C)) := by
    simp only [a,triple_succ,triple_zero]
  have h₂ : a ⟨2,by omega⟩ = mixedVolume (Fin.cons B (Fin.cons B (copies n k A C))) := by
    simp only [a,triple_succ,triple_zero]
  have hm : a ⟨k+2,by omega⟩ = mixedVolume (Fin.cons B (copies (n+1) (k+1) B C)) := by
    simp only [a,triple_full,copies_succ]
  have hh := log_concave_step (m:=k+2) (by omega) hp
    (fun _ hj hj' => af_triple (by omega) hj hj' B A C) (by rw [h₀,h₁,hm]; exact he)
  rw [h₀,h₁,h₂,copies_succ n k A C,cons_swap mixedVolume_comp_perm B A] at hh
  exact hh

end CapillaryLp

