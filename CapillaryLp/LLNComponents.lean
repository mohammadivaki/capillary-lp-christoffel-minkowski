import CapillaryLp.LLNPointwise
import CapillaryLp.LLNFormulaBounds

/-! # The six bounded linear maps in (3.1), (3.2) and (3.8) -/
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
open scoped Matrix.Norms.Elementwise

namespace LLN

variable {B : HolderModel n R α m ℝ} {M : HolderModel n R α 4 ℝ}
    {N : HolderModel n R α 2 ℝ} {H : HolderModel n R α 3 ℝ}
    {G : HolderModel n R α 0 ℝ} {L : HolderModel n R α 1 ℝ}
    {d t : ℝ} {A : E n → DualMat n} {β : E n → E n}

theorem point_operator [CompleteSpace X] (B : HolderModel n R α m ℝ)
    (hr : RangeCondition R α) (F : X → E n → ℝ)
    (hl : ∀ s v (c : ℝ), ∀ x ∈ disk n R, F (s + c • v) x = F s x + c • F v x)
    (he : ∀ s, ∀ x ∈ disk n R, F s (-x) = F s x)
    (hb : ∀ C : ℝ, UniformRegular R α m (fun s : closedBall (0:X) C => F s.val)) :
    ∃ D : X →L[ℝ] B.Even, ∀ s, EqOn (B.function (D s)) (F s) (disk n R) :=
  disk_operator B hr F (fun s v c _ hx => hl s v c _ hx) he hb

theorem P_components (hr : RangeCondition R α) (he : ∀ z ∈ disk n R, A (-z) = A z)
    (s v : M.Even) (c d t : ℝ) (hx : x ∈ disk n R) :
    let a := rep M hr (s + c • v)
    let b := rep M hr s
    let f := rep M hr v
    let h := fun x : E n => d • x
    P₁ A t a x = P₁ A t b x + c • P₁ A t f x ∧
    P₃ R h t a x = P₃ R h t b x + c • P₃ R h t f x := by
  have hh := P_add hr he s v c d t hx
  simp only [P,Prod.mk_add_mk,Prod.smul_mk,Prod.mk.injEq] at hh
  exact ⟨hh.1,hh.2.2⟩

theorem P_parts_even (hR : 0 < R) (he : ∀ z ∈ disk n R, A (-z) = A z)
    (hu : C4 R u) (hv : EvenOn R u) (d t : ℝ) (hx : x ∈ disk n R) :
    P₁ A t u (-x) = P₁ A t u x ∧
    P₃ R (fun z => d • z) t u (-x) = P₃ R (fun z => d • z) t u x := by
  have hh := P_even hR he (β:=fun z => d • z) (fun _ _ => smul_neg _ _) hu hv hx t
  simp only [P,Prod.mk.injEq] at hh
  exact ⟨hh.1,hh.2.2⟩

theorem uniform_fixed_P₁ {U : ι → E n → ℝ} (hr : RangeCondition R α)
    (hu : ∀ i, C4 R (U i)) (h : UniformRegular R α 4 U) (ha : Regular R α 1 A) (t : ℝ) :
    UniformRegular R α 0 (fun i => P₁ A t (U i)) :=
  uniform_P₁ (U:=U) (B:=fun _ => A) hr hu h (UniformRegular.fixed ha hr.low) t

theorem uniform_fixed_P₃ {U : ι → E n → ℝ} (hr : RangeCondition R α)
    (hu : ∀ i, C4 R (U i)) (h : UniformRegular R α 4 U) (d t : ℝ) :
    UniformRegular R α 1 (fun i => P₃ R (fun x => d • x) t (U i)) :=
  uniform_P₃ (U:=U) hr hu h d t

theorem S₁_exists (N : HolderModel n R α 2 ℝ) (G : HolderModel n R α 0 ℝ)
    (hr : RangeCondition R α) :
    ∃ D : N.Even →L[ℝ] G.Even, ∀ s,
      EqOn (G.function (D s)) (S₁ (rep N hr s)) (disk n R) := by
  apply point_operator G hr
  · intro s v c x hx
    exact congrArg (fun z : ℝ × ℝ × ℝ => z.1) (J_add hr s v (by decide) c hx)
  · intro s x hx
    exact congrArg (fun z : ℝ × ℝ × ℝ => z.1)
      (J_even hr.pos (rep2 hr s) (rep_even hr s) (rep2 hr s) (rep_even hr s) hx)
  intro C
  have hu := uniform_rep hr (s:=fun z : closedBall (0:N.Even) C => z.val)
    (C:=C) (fun z => mem_closedBall_zero_iff.mp z.2)
  exact uniform_S₁ hr (fun z => rep2 hr z.val) hu

theorem S₂_exists (N : HolderModel n R α 2 ℝ) (L : HolderModel n R α 1 ℝ)
    (hr : RangeCondition R α) :
    ∃ D : N.Even →L[ℝ] L.Even, ∀ s,
      EqOn (L.function (D s)) (S₂ R (rep N hr s)) (disk n R) := by
  apply point_operator L hr
  · intro s v c x hx
    exact congrArg (fun z : ℝ × ℝ × ℝ => z.2.1) (J_add hr s v (by decide) c hx)
  · intro s x hx
    exact congrArg (fun z : ℝ × ℝ × ℝ => z.2.1)
      (J_even hr.pos (rep2 hr s) (rep_even hr s) (rep2 hr s) (rep_even hr s) hx)
  intro C
  have hu := uniform_rep hr (s:=fun z : closedBall (0:N.Even) C => z.val)
    (C:=C) (fun z => mem_closedBall_zero_iff.mp z.2)
  exact uniform_S₂ hr (fun z => rep2 hr z.val) hu

theorem T_exists (H : HolderModel n R α 3 ℝ) (L : HolderModel n R α 1 ℝ)
    (hr : RangeCondition R α) :
    ∃ D : H.Even →L[ℝ] L.Even, ∀ s,
      EqOn (L.function (D s)) (T R (rep H hr s)) (disk n R) := by
  apply point_operator L hr
  · intro s v c x hx
    exact congrArg (fun z : ℝ × ℝ × ℝ => z.2.2) (J_add hr s v (by decide) c hx)
  · intro s x hx
    exact congrArg (fun z : ℝ × ℝ × ℝ => z.2.2)
      (J_even hr.pos (rep3 hr s).c2 (rep_even hr s) (rep3 hr s).c2 (rep_even hr s) hx)
  intro C
  have hu := uniform_rep hr (s:=fun z : closedBall (0:H.Even) C => z.val)
    (C:=C) (fun z => mem_closedBall_zero_iff.mp z.2)
  exact uniform_T hr (fun z => rep3 hr z.val) hu

set_option maxHeartbeats 280000 in
theorem P₁_exists (M : HolderModel n R α 4 ℝ) (G : HolderModel n R α 0 ℝ)
    (hr : RangeCondition R α)
    (ha : Regular R α 1 A) (he : ∀ z ∈ disk n R, A (-z) = A z) (t : ℝ) :
    ∃ D : M.Even →L[ℝ] G.Even, ∀ s,
      EqOn (G.function (D s)) (P₁ A t (rep M hr s)) (disk n R) := by
  apply point_operator G hr (fun s : M.Even => P₁ A t (rep M hr s))
  · intro s v c x hx
    exact (P_components hr he s v c 0 t hx).1
  · intro s x hx
    exact (P_parts_even hr.pos he (rep4 hr s) (rep_even hr s) 0 t hx).1
  intro C
  have hu := uniform_rep hr (s:=fun z : closedBall (0:M.Even) C => z.val)
    (C:=C) (fun z => mem_closedBall_zero_iff.mp z.2)
  exact uniform_fixed_P₁ (U:=fun z : closedBall (0:M.Even) C => rep M hr z.val) hr (fun z => rep4 hr z.val) hu ha t

set_option maxHeartbeats 280000 in
theorem P₂_exists (M : HolderModel n R α 4 ℝ) (L : HolderModel n R α 1 ℝ)
    (hr : RangeCondition R α)
    (ha : Regular R α 1 A) (he : ∀ z ∈ disk n R, A (-z) = A z) :
    ∃ D : M.Even →L[ℝ] L.Even, ∀ s,
      EqOn (L.function (D s)) (P₂ R A (rep M hr s)) (disk n R) := by
  apply point_operator L hr (fun s : M.Even => P₂ R A (rep M hr s))
  · intro s v c x hx
    exact congrArg (fun z : ℝ × ℝ × ℝ => z.2.1) (P_add hr he s v c 0 0 hx)
  · intro s x hx
    exact congrArg (fun z : ℝ × ℝ × ℝ => z.2.1)
      (P_even hr.pos he (β:=fun x => (0:ℝ) • x) (fun _ _ => smul_neg _ _)
        (rep4 hr s) (rep_even hr s) hx 0)
  intro C
  have hu := uniform_rep hr (s:=fun z : closedBall (0:M.Even) C => z.val)
    (C:=C) (fun z => mem_closedBall_zero_iff.mp z.2)
  exact uniform_P₂ hr (fun z => rep4 hr z.val) hu (UniformRegular.fixed ha hr.low)

set_option maxHeartbeats 280000 in
theorem P₃_exists (M : HolderModel n R α 4 ℝ) (L : HolderModel n R α 1 ℝ)
    (hr : RangeCondition R α) (d t : ℝ) :
    ∃ D : M.Even →L[ℝ] L.Even, ∀ s,
      EqOn (L.function (D s)) (P₃ R (fun x => d • x) t (rep M hr s)) (disk n R) := by
  let B : E n → DualMat n := fun _ => 0
  have he : ∀ z ∈ disk n R, B (-z) = B z := fun _ _ => rfl
  apply point_operator L hr (fun s : M.Even => P₃ R (fun x => d • x) t (rep M hr s))
  · intro s v c x hx
    exact (P_components hr he s v c d t hx).2
  · intro s x hx
    exact (P_parts_even hr.pos he (rep4 hr s) (rep_even hr s) d t hx).2
  intro C
  have hu := uniform_rep hr (s:=fun z : closedBall (0:M.Even) C => z.val)
    (C:=C) (fun z => mem_closedBall_zero_iff.mp z.2)
  exact uniform_fixed_P₃ (U:=fun z : closedBall (0:M.Even) C => rep M hr z.val) hr (fun z => rep4 hr z.val) hu d t

end LLN

end CapillaryLp.DiskSpace
