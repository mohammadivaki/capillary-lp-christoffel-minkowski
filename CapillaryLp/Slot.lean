import CapillaryLp.Maclaurin
import CapillaryLp.MdOrder
import Mathlib.Analysis.Matrix.Normed

/-! # The mixed discriminant as a multilinear form -/
noncomputable section

open Set Metric Filter Topology
open scoped RealInnerProductSpace ContDiff

namespace CapillaryLp

variable {n : ℕ} {R : ℝ} {u v : E n → ℝ} {x y : E n}

open Matrix
open scoped Matrix.Norms.Elementwise

open Function

variable {k : ℕ} {A B C : Mat n}

private abbrev decFin (n : ℕ) : DecidableEq (Fin n) := inferInstance

def discriminantMap (n : ℕ) : MultilinearMap (RingHom.id ℝ) (fun _ : Fin n => Mat n) ℝ where
  toFun := mixedDiscriminant
  map_update_add' := by
    intro inst X i A B
    have h : inst = decFin n := Subsingleton.elim _ _
    subst inst
    exact mixedDiscriminant_update_add X i A B
  map_update_smul' := by
    intro inst X i t A
    have h : inst = decFin n := Subsingleton.elim _ _
    subst inst
    exact mixedDiscriminant_update_smul X i t A

def disc (n : ℕ) : ContinuousMultilinearMap ℝ (fun _ : Fin n => Mat n) ℝ :=
  ⟨discriminantMap n,(discriminantMap n).continuous_of_finiteDimensional⟩

@[simp] theorem disc_apply (X : Fin n → Mat n) : disc n X = mixedDiscriminant X := rfl

/-- The first variation divided by the degree k. -/
def slot (k : ℕ) (A B : Mat n) : Mat n →L[ℝ] ℝ :=
  if hn : 0 < n then (disc n).toContinuousLinearMap (copies n k A B) ⟨0,hn⟩ else 0

theorem slot_apply (hn : 0 < n) (k : ℕ) (A B C : Mat n) :
    slot k A B C = mixedDiscriminant (update (copies n k A B) ⟨0,hn⟩ C) := by
  rw [slot,dite_eq_left hn,ContinuousMultilinearMap.toContinuousLinearMap_apply,disc_apply]

theorem slot_swap {X : Fin n → Mat n} {i j : Fin n} (h : X i = X j) (C : Mat n) :
    mixedDiscriminant (update X i C) = mixedDiscriminant (update X j C) := by
  rw [← mixedDiscriminant_comp_perm (update X j C) (Equiv.swap i j)]
  refine congrArg mixedDiscriminant (funext fun l => ?_)
  by_cases hi : l = i
  · simp [hi]
  by_cases hj : l = j
  · subst l
    simp [hi,Ne.symm hi,h]
  simp [hi,hj,Equiv.swap_apply_of_ne_of_ne hi hj]

theorem slot_at (_hk : k ≤ n) (A B C : Mat n) {i : Fin n} (hi : i.val < k) :
    mixedDiscriminant (update (copies n k A B) i C) = slot k A B C := by
  rw [slot_apply (by omega)]
  exact slot_swap (by simp [copies,hi,show 0 < k by omega]) _

theorem slot_last (hk : k ≤ n) (A B C : Mat n) {i : Fin n} (hi : k ≤ i.val) :
    mixedDiscriminant (update (copies n k A B) i C) = slot (n-k) B A C := by
  rw [← mixedDiscriminant_comp_perm _ Fin.revPerm,
    ← slot_at (Nat.sub_le n k) B A C (i := i.rev) (by simp [Fin.val_rev]; omega)]
  refine congrArg mixedDiscriminant (funext fun l => ?_)
  by_cases h : l = i.rev
  · simp [h]
  have h' : l.rev ≠ i := fun e => h (by rw [← e,Fin.rev_rev])
  simp only [Function.comp_apply,Fin.revPerm_apply,update_of_ne h',update_of_ne h,copies,
    Fin.val_rev]
  split <;> split <;> first | rfl | omega

theorem slot_left (hk : 1 ≤ k) (hkn : k ≤ n) (A B : Mat n) :
    slot k A B A = md k A B := by
  rw [slot_apply (by omega)]
  let i : Fin n := ⟨0,by omega⟩
  have he : copies n k A B i = A := ite_eq_left hk
  exact congrArg mixedDiscriminant ((congrArg (update (copies n k A B) i) he.symm).trans
    (update_eq_self _ _))

theorem slot_right (hk : 1 ≤ k) (hkn : k ≤ n) (A B : Mat n) :
    slot k A B B = md (k-1) A B := by
  let i : Fin n := ⟨k-1,by omega⟩
  rw [← slot_at hkn A B B (i := i) (by simp [i]; omega)]
  refine congrArg mixedDiscriminant (funext fun j => ?_)
  by_cases h : j = i
  · simp [h,i,copies]
  have h' : j.val ≠ k-1 := fun e => h (Fin.ext e)
  rw [update_of_ne h]
  simp [copies,show j.val < k ↔ j.val < k-1 by omega]

theorem slot_nn (ha : A.PosSemidef) (hb : B.PosSemidef) (hc : C.PosSemidef) (k : ℕ) :
    0 ≤ slot k A B C := by
  by_cases hn : 0 < n
  · rw [slot_apply hn]
    refine mixedDiscriminant_nonneg_of_posSemidef fun i => ?_
    rw [update_apply]
    split
    · exact hc
    unfold copies
    split <;> assumption
  · simp [slot,hn]

theorem slot_mono (ha : A.PosSemidef) (hb : B.PosSemidef) {D : Mat n}
    (hc : (D-C).PosSemidef) (k : ℕ) : slot k A B C ≤ slot k A B D :=
  sub_nonneg.mp (by simpa using slot_nn ha hb hc k)

theorem slot_power (hk : 1 ≤ k) (hkn : k ≤ n)
    (ha : A.PosDef) (hb : B.PosDef) (hc : C.PosDef) :
    md k A B ^ (k-1) * md k C B ≤ slot k A B C ^ k := by
  let a (i : Fin (k+1)) := mixedDiscriminant (triple n k i.val C A B)
  have hp (i : Fin (k+1)) : 0 < a i := by
    refine mixedDiscriminant_pos_of_posDef fun j => ?_
    unfold triple
    split
    · exact hc
    split <;> assumption
  have h := ConvexBody.pow_ge_mul_pow_of_log_concave hk hp (fun _ hj hj' =>
    md_triple hkn hj hj' hc.posSemidef ha.posSemidef hb.posSemidef) _ hk
  have hn : 0 < n := by omega
  have he : triple n k 1 C A B = update (copies n k A B) ⟨0,hn⟩ C := by
    funext j
    by_cases hj : j.val = 0
    · have hje : j = ⟨0,hn⟩ := Fin.ext hj
      simp [hje,triple]
    have hj' : j ≠ ⟨0,hn⟩ := fun e => hj (congrArg Fin.val e)
    rw [update_of_ne hj']
    simp [triple,copies,hj]
  rw [slot_apply hn]
  simpa only [a,Fin.val_zero,triple_zero,triple_full,pow_one,he,md] using h


end CapillaryLp

