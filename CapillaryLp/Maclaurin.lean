import CapillaryLp.AF
import CapillaryLp.Mixed
import PaperLib.Geometry.Convex.MixedVolume.MixedDiscriminantHyperbolicity

/-! # Newton and Maclaurin inequalities for the mixed Hessians -/
noncomputable section

open Set Metric Filter Topology
open scoped RealInnerProductSpace ContDiff

namespace CapillaryLp

variable {n : ℕ} {R : ℝ} {u v : E n → ℝ} {x y : E n}

open Matrix Function

variable {k j m : ℕ} {A B C : Mat n}

def nextTwo (i : Fin (n-2)) : Fin n := ⟨i.val + 2,by omega⟩

theorem md_update (hn : 2 ≤ n) (A B : Mat n) (X : Fin n → Mat n) :
    update (update X ⟨0,by omega⟩ A) ⟨1,by omega⟩ B =
      mdTuple A B (fun i => X (nextTwo i)) := by
  funext i
  by_cases h : i.val = 0
  · have he : i = ⟨0,by omega⟩ := Fin.ext h
    rw [he]
    simp [mdTuple]
  by_cases h' : i.val = 1
  · have he : i = ⟨1,by omega⟩ := Fin.ext h'
    rw [he]
    simp [mdTuple]
  have hi : i ≠ ⟨0,by omega⟩ := fun e => h (congrArg Fin.val e)
  have hi' : i ≠ ⟨1,by omega⟩ := fun e => h' (congrArg Fin.val e)
  rw [update_of_ne hi',update_of_ne hi,mdTuple,dite_eq_right h,dite_eq_right h']
  exact congrArg X (Fin.ext (by simp [nextTwo]; omega))

theorem md_triple (hm : m ≤ n) (hj : 1 ≤ j) (hj' : j+1 ≤ m)
    (ha : A.PosSemidef) (hb : B.PosSemidef) (hc : C.PosSemidef) :
    mixedDiscriminant (triple n m (j-1) A B C) * mixedDiscriminant (triple n m (j+1) A B C) ≤
      mixedDiscriminant (triple n m j A B C) ^ 2 := by
  have hn : 2 ≤ n := by omega
  obtain ⟨σ,X,h₁,h₂,h₃⟩ := triple_step hm hj hj' A B C
  have he (i : Fin (n-2)) : (X (nextTwo i)).PosSemidef := by
    let l : Fin n := nextTwo i
    have hl : l ≠ ⟨0,by omega⟩ := by simp [l,nextTwo]
    have hl' : l ≠ ⟨1,by omega⟩ := by simp [l,nextTwo]
    have he := congrFun h₂ l
    rw [update_of_ne hl',update_of_ne hl] at he
    change (X l).PosSemidef
    rw [← he,Function.comp_apply,triple]
    split
    · exact ha
    split <;> assumption
  have h := mixedDiscriminant_mdTuple_mul_le_sq_of_posSemidef hn
    (isHermitian_iff_isSymm.mp ha.isHermitian) hb (P := fun i => X (nextTwo i)) he
  rw [← md_update hn A A X,← md_update hn B B X,← md_update hn A B X,← h₁,← h₂,← h₃,
    mixedDiscriminant_comp_perm,mixedDiscriminant_comp_perm,mixedDiscriminant_comp_perm,
    mul_comm] at h
  exact h

theorem md_newton (hj : 1 ≤ j) (hj' : j+1 ≤ n) (ha : A.PosSemidef) (hb : B.PosSemidef) :
    md (j-1) A B * md (j+1) A B ≤ md j A B ^ 2 := by
  have h (i : ℕ) : triple n n i A B B = copies n i A B := by funext l; simp [triple,copies]
  simpa only [h,md] using md_triple le_rfl hj hj' ha hb hb

theorem md_maclaurin (ha : A.PosDef) (hb : B.PosDef) (hj : 1 ≤ j) (hjn : j ≤ n) (hk : k ≤ j) :
    B.det^(j-k) * md j A B ^ k ≤ md k A B ^ j := by
  let a (l : Fin (j+1)) := md l.val A B
  have hp (l : Fin (j+1)) : 0 < a l := md_pos ha hb _
  have h := ConvexBody.pow_ge_mul_pow_of_log_concave hj hp (fun _ hl hl' =>
    md_newton hl (hl'.trans hjn) ha.posSemidef hb.posSemidef) _ hk
  simpa only [a,Fin.val_zero,md_zero] using h

theorem md_high (ha : A.PosDef) (hk : 1 ≤ k) (hkj : k ≤ j) (hj : j ≤ n)
    (h : md k A 1 ≤ 1) : md j A 1 ≤ 1 := by
  have he := md_maclaurin ha PosDef.one (hk.trans hkj) hj hkj
  rw [det_one,one_pow,one_mul] at he
  apply le_of_pow_le_pow_left₀ (by omega : k ≠ 0) zero_le_one
  rw [one_pow]
  exact he.trans (pow_le_one₀ (md_pos ha PosDef.one _).le h)


end CapillaryLp

