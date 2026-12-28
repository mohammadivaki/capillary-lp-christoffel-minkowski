import CapillaryLp.MatrixAction

/-! # Affine dependence of the mixed Hessian on one pure second derivative -/
noncomputable section

open Set Metric Filter Topology
open scoped RealInnerProductSpace ContDiff

namespace CapillaryLp

variable {n : ℕ} {R : ℝ} {u v : E n → ℝ} {x y : E n}

open Matrix
open scoped Matrix.Norms.Elementwise

open Function
variable {k : ℕ} {i j : Fin n} {H P : Mat n}

theorem det_parallel_columns (h : i ≠ j) (hi : ∀ l, H l i = x l * y i)
    (hj : ∀ l, H l j = x l * y j) : H.det = 0 := by
  by_cases hz : y j = 0
  · exact det_eq_zero_of_column_eq_zero j fun l => by rw [hj,hz,mul_zero]
  rw [← det_updateCol_add_smul_self H h (-(y i) / y j)]
  apply det_eq_zero_of_column_eq_zero i
  intro l
  simp only [updateCol_self,hi,hj,smul_eq_mul]
  field_simp
  ring

theorem disc_parallel {A : Fin n → Mat n} (h : i ≠ j) (hi : A i = outer x y)
    (hj : A j = outer x y) : mixedDiscriminant A = 0 := by
  rw [mixedDiscriminant_eq_sum_perm]
  refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun τ _ => ?_)
  let B : Mat n := Matrix.of fun l a => A (τ a) l a
  have he : B.det = 0 := by
    refine det_parallel_columns (x:=x) (y:=y) (τ.symm.injective.ne h) ?_ ?_
    · intro l
      simp only [B,of_apply,Equiv.apply_symm_apply,hi,outer,vecMulVec_apply]
    · intro l
      simp only [B,of_apply,Equiv.apply_symm_apply,hj,outer,vecMulVec_apply]
  rw [Matrix.det_apply'] at he
  exact he

theorem slot_along_outer (hn : 0 < n) (k : ℕ) (H P : Mat n) (x y : E n) (t : ℝ) :
    slot k (H + t • outer x y) P (outer x y) = slot k H P (outer x y) := by
  let i : Fin n := ⟨0,hn⟩
  let X := outer x y
  let A (s : ℝ) := update (copies n k (H + s • X) P) i X
  let A' := update (copies n k X 0) i (0:Mat n)
  have hc (s : ℝ) : HasDerivAt A A' s := by
    refine hasDerivAt_pi.mpr fun j => ?_
    by_cases h : j = i
    · simpa only [A,A',h,update_self] using hasDerivAt_const s X
    by_cases hj : j.val < k
    · simp only [A,A',update_of_ne h,copies,hj,ite_true]
      simpa only [one_smul] using ((hasDerivAt_id' s).smul_const X).const_add H
    simpa only [A,A',update_of_ne h,copies,hj,ite_false] using hasDerivAt_const s P
  have hd (s : ℝ) : HasDerivAt (fun r => disc n (A r)) 0 s := by
    apply (((disc n).hasFDerivAt _).comp_hasDerivAt s (hc s)).congr_deriv
    erw [ContinuousMultilinearMap.linearDeriv_apply]
    refine Finset.sum_eq_zero fun j _ => ?_
    change mixedDiscriminant (update (A s) j (A' j)) = 0
    by_cases h : j = i
    · rw [show A' j = 0 by simp [A',h],mixedDiscriminant_update_zero]
    by_cases hj : j.val < k
    · apply disc_parallel (x:=x) (y:=y) h
      · simp [A',h,copies,hj,X]
      · simp [A,Ne.symm h,X]
    rw [show A' j = 0 by simp [A',h,copies,hj],mixedDiscriminant_update_zero]
  have he := is_const_of_deriv_eq_zero (fun s => (hd s).differentiableAt)
    (fun s => (hd s).deriv) t 0
  simpa only [disc_apply,A,X,i,zero_smul,add_zero,slot_apply hn] using he

theorem md_along_outer (hk : k ≤ n) (hn : 0 < n) (H P : Mat n) (x y : E n) (t : ℝ) :
    md k (H + t • outer x y) P =
      md k H P + t * (k * slot k H P (outer x y)) := by
  let c := (k:ℝ) * slot k H P (outer x y)
  let F (s : ℝ) := md k (H + s • outer x y) P - s * c
  have hd (s : ℝ) : HasDerivAt F 0 s := by
    have hu : HasDerivAt (fun r : ℝ => H + r • outer x y) (outer x y) s := by
      simpa only [one_smul] using! ((hasDerivAt_id' s).smul_const (outer x y)).const_add H
    have he := (md_hasDeriv hk hu (hasDerivAt_const s P)).sub ((hasDerivAt_id' s).mul_const c)
    simpa only [F,c,slot_along_outer hn,map_zero,mul_zero,add_zero,one_mul,sub_self] using! he
  have he := is_const_of_deriv_eq_zero (fun s => (hd s).differentiableAt)
    (fun s => (hd s).deriv) t 0
  simpa only [F,c,zero_smul,add_zero,zero_mul,sub_zero,sub_eq_iff_eq_add] using he

end CapillaryLp

