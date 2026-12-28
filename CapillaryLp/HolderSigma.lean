import CapillaryLp.HolderHessian

/-! # The mixed Hessian polynomial as a smooth map between Hölder spaces -/
noncomputable section

open Set Metric Filter Topology TauCeti
open scoped NNReal RealInnerProductSpace ContDiff

namespace CapillaryLp.DiskSpace

variable {ι : Type} {n : ℕ} {R : ℝ} {α : ℝ≥0} {x y : E n}
    {X Y Z : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {f f' : E n → X} {g : E n → Y} {D : E n → E n →L[ℝ] X} {m j : ℕ}
    {u v : E n → ℝ} {a b : E n}

open HolderModel

variable {M : HolderModel n R α (m+2) ℝ} {N : HolderModel n R α m ℝ}
    {J : HolderModel n R α (m+1) ℝ} {k : ℕ} {F G : X → E n → ℝ}

open Matrix

namespace SmoothField

theorem discriminant (hr : RangeCondition R α) {A : X → E n → Fin n → Mat n}
    (hA : ∀ l i j : Fin n, SmoothField N (fun z x => A z x l i j)) :
    SmoothField N (fun z x => mixedDiscriminant (A z x)) := by
  simp only [mixedDiscriminant_eq_sum_perm]
  refine (const hr _).mul (sum hr _ (fun τ => sum hr _ (fun σ => ?_))) hr
  exact (const hr _).mul (prod hr _ (fun i => hA (τ i) (σ i) i)) hr

variable (M N)

theorem mixed (hr : RangeCondition R α) (k : ℕ) :
    SmoothField N (fun z x => md k (matrixField M z x) (Hess w x)) := by
  apply discriminant hr (A:=fun z x => copies n k (matrixField M z x) (Hess w x))
  intro l i j
  by_cases h : l.val < k
  · simpa only [copies,h,ite_true] using entry M N hr i j
  simpa only [copies,h,ite_false] using model_entry (X:=M.Even) N hr i j

theorem normalized (hr : RangeCondition R α) (k : ℕ) :
    SmoothField N (fun z x => (n.choose k : ℝ) *
      md k (matrixField M z x) (Hess w x) / (Hess w x).det) := by
  have hw : Smooth R (fun x : E n => w x ^ (n+2)) :=
    fun _ _ => w_smooth.contDiffAt.pow _
  have he : EvenOn R (fun x : E n => w x ^ (n+2)) := fun x _ => by simp only [w_neg]
  refine (((const hr (n.choose k : ℝ)).mul (mixed M N hr k) hr).mul (fixed hr hw he) hr).congr ?_
  intro z x _
  simp only [det_Hess_w,div_inv_eq_mul]

end SmoothField

variable (M N)

theorem holder_sigma (hr : RangeCondition R α) (k : ℕ) :
    ∃ S : M.Even → N.Even, ContDiff ℝ ∞ S ∧ ∀ z u, C2 R u → EqOn (M.function z) u (disk n R) →
      EqOn (N.function (S z)) (sigma k (CapillaryLp.lift u)) (disk n R) := by
  obtain ⟨S,hS,he⟩ := SmoothField.normalized M N hr k
  obtain ⟨W,hW⟩ := M.multiply hr (u:=w) (fun _ _ => w_smooth.contDiffAt)
    (fun x _ => w_pos x) (fun x _ => w_neg x)
  refine ⟨S ∘ W,hS.comp W.contDiff,fun z u hu hz => ?_⟩
  have hL : C2 R (CapillaryLp.lift u) := fun _ hx => (w_cd2 _).mul (hu _ hx)
  have he' : EqOn (M.function (W z)) (CapillaryLp.lift u) (disk n R) :=
    fun _ hx => (hW z hx).trans (congrArg (w _ * ·) (hz hx))
  intro x hx
  simp only [Function.comp_apply,he _ hx,matrixField_eq M hr.pos he' hL hx]
  rfl

end CapillaryLp.DiskSpace

