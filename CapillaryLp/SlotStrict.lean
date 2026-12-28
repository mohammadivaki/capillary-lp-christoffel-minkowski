import CapillaryLp.MatrixAction
import CapillaryLp.Inverse

/-! # Positivity of the linearization at a semidefinite matrix -/
noncomputable section

open Set Metric Filter Topology
open scoped RealInnerProductSpace ContDiff

namespace CapillaryLp

variable {n : ℕ} {R : ℝ} {u v : E n → ℝ} {x y : E n}

open Matrix
open scoped Matrix.Norms.Elementwise

variable {k : ℕ} {H P Y Z : Mat n} {a b : E n}

open Function
variable {c : ℝ}

theorem slot_tail_bound (hk : 1 ≤ k) (hkn : k < n)
    (hh : H.PosSemidef) (hp : P.PosSemidef) (hy : Y.PosSemidef) (hc : (c • P - H).PosSemidef) :
    slot (n-k) P H Y ≤ c * slot k H P Y := by
  let i : Fin n := ⟨k,hkn⟩
  let j : Fin n := ⟨0,by omega⟩
  let X := update (copies n k H P) j Y
  have hji : j ≠ i := by simp [i,j]; omega
  have hj : j.val < k := hk
  have hi : k ≤ i.val := le_rfl
  have he : mixedDiscriminant (update X i H) = slot (n-k) P H Y := by
    have hg : update X i H = (update (copies n k H P) i Y) ∘ Equiv.swap i j := by
      funext l
      by_cases hl : l = i
      · simp [hl,hji,copies,hj]
      by_cases hl' : l = j
      · simp [hl',X,hji]
      simp [X,hl,hl',Equiv.swap_apply_of_ne_of_ne hl hl']
    rw [hg,mixedDiscriminant_comp_perm,slot_last hkn.le H P Y hi]
  have hX : X i = P := by unfold X; rw [update_of_ne (Ne.symm hji),copies,ite_eq_right (not_lt.mpr hi)]
  have he' : mixedDiscriminant (update X i (c • P)) = c * slot k H P Y := by
    have he : update X i P = X := by rw [← hX,update_eq_self]
    rw [mixedDiscriminant_update_smul,he]
    exact congrArg (c * ·) (slot_at hkn.le H P Y hj)
  rw [← he,← he']
  apply mixed_mono
  · intro l
    simp only [X,update_apply,copies]
    split_ifs <;> assumption
  · intro l
    by_cases hl : l = i
    · simpa [hl]
    · rw [update_of_ne hl,update_of_ne hl,sub_self]; exact PosSemidef.zero

theorem outer_add (x y : E n) (t : ℝ) :
    outer (x + t • y) (x + t • y) =
      outer x x + t • symOuter y x + t^2 • outer y y := by
  ext i j
  simp [outer,symOuter,vecMulVec_apply]
  ring

theorem positive_cross_zero {L : Mat n →L[ℝ] ℝ} (hl : ∀ M, M.PosSemidef → 0 ≤ L M)
    (hx : L (outer x x) = 0) (y : E n) : L (symOuter y x) = 0 := by
  let f (t : ℝ) := L (outer x x) + t * L (symOuter y x) + t^2 * L (outer y y)
  have he (t : ℝ) : f t = L (outer (x+t • y) (x+t • y)) := by
    rw [outer_add,map_add,map_add,map_smul,map_smul]
    rfl
  have hm : IsLocalMin f 0 := Eventually.of_forall fun t => by
    rw [he t]
    exact (show f 0 = 0 by simp [f,hx]).le.trans (hl _ (outer_psd _))
  exact hm.hasDerivAt_eq_zero (Jet.poly (L (outer x x)) (L (symOuter y x)) (L (outer y y))).first

theorem act_inv (hp : P.PosDef) (x : E n) : act P (act P⁻¹ x) = x := by
  rw [← act_mul,Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hp.det_pos.ne'),act_one]

theorem slot_strict (hk : 1 ≤ k) (hkn : k < n)
    (hh : H.PosSemidef) (hp : P.PosDef) (hm : 0 < md k H P)
    (hc : (c • P - H).PosSemidef) (ha : a ≠ 0) : 0 < slot k H P (outer a a) := by
  have h := slot_nn hh hp.posSemidef (outer_psd a) k
  by_contra! h'
  have he := le_antisymm h' h
  have hb := slot_tail_bound hk hkn hh hp.posSemidef (outer_psd a) hc
  rw [he,mul_zero] at hb
  have hz := le_antisymm hb (slot_nn hp.posSemidef hh (outer_psd a) (n-k))
  have hd := md_outer hkn.le hh.isHermitian hp.isHermitian (act P⁻¹ a) a
  rw [act_inv hp,positive_cross_zero (fun _ h => slot_nn hh hp.posSemidef h k) he,
    symOuter,map_add,hz] at hd
  have hl : 0 < ⟪a,act P⁻¹ a⟫ := by
    rw [real_inner_comm,inner_act,form]
    simpa only [star_trivial] using hp.inv.dotProduct_mulVec_pos (show a.ofLp ≠ 0 by simpa)
  linarith only [hd,mul_pos hl hm]

end CapillaryLp

