import CapillaryLp.LLNOperators

/-! # The second-order oblique operator on even Hölder spaces -/

noncomputable section

open Set Metric Filter Topology
open scoped NNReal RealInnerProductSpace ContDiff Matrix.Norms.Elementwise

namespace CapillaryLp.DiskSpace.LLN

variable {n : ℕ} {R N : ℝ} {u v y h : E n → ℝ} {x a : E n}
    {A : E n → DualMat n} {β : E n → E n}

open HolderModel

variable {α : ℝ≥0} {M : HolderModel n R α 4 ℝ} {D : HolderModel n R α 2 ℝ}
    {H : HolderModel n R α 3 ℝ} {l L d c : ℝ}

structure IsSecond (A : E n → DualMat n) (d c : ℝ)
    (B : M.Even →L[ℝ] Input D H) : Prop where
  first : ∀ s u, C4 R u → EqOn (M.function s) u (disk n R) →
    EqOn (D.function (B s).1) (linearOp A u) (disk n R)
  second : ∀ s u, C4 R u → EqOn (M.function s) u (disk n R) →
    ∀ x : Rim n R, H.boundaryAt x (B s).2 = fderiv ℝ u x (d • (x:E n)) + c * u x

theorem second_interior (M : HolderModel n R α 4 ℝ) (N : HolderModel n R α 2 ℝ)
    (hr : RangeCondition R α) (ha : Regular R α 2 A) (he : ∀ x ∈ disk n R, A (-x) = A x) :
    ∃ B : M.Even →L[ℝ] N.Even, ∀ s,
      EqOn (N.function (B s)) (linearOp A (rep M hr s)) (disk n R) := by
  apply disk_operator N hr
  · intro s v t x hx
    have hc (z : M.Even) := (rep4 hr z).c3.c2
    have hv : C2 R (rep M hr s + t • rep M hr v) :=
      fun _ hz => (hc s _ hz).add ((hc v _ hz).const_smul t)
    simp only [linearOp,disk_Hess_eq hr.pos (hc _) hv (rep_add hr s v t) hx,
      Hess_linear_comb (hc s _ hx) (hc v _ hx),map_add,map_smul,Pi.add_apply,Pi.smul_apply]
  · intro s x hx
    rw [linearOp,linearOp,he x hx,hess_even hr.pos (rep4 hr s).c3.c2 (rep_even hr s) hx]
  intro C
  have hu := uniform_rep hr (s:=fun z : closedBall (0:M.Even) C => z.val)
    (C:=C) (fun z => mem_closedBall_zero_iff.mp z.2)
  have hh := (uniform_D2 hr (fun z : closedBall (0:M.Even) C => (rep4 hr z.val).c3.c2) hu).linear (matOf n)
  have hp := @UniformRegular.prod (closedBall (0:M.Even) C) n R α (DualMat n) _ _ _ _ _ 2 _ _
    (inferInstanceAs (FiniteDimensional ℝ (DualMat n))) _ (UniformRegular.fixed ha hr.low) hh
  exact @UniformRegular.post _ n R α _ ℝ _ _ _ _ 2 _
    (inferInstanceAs (FiniteDimensional ℝ (DualMat n × Mat n))) _ hp
    (fun z => z.1 z.2) (by fun_prop)

theorem second_boundary (M : HolderModel n R α 4 ℝ) (H : HolderModel n R α 3 ℝ)
    (hr : RangeCondition R α) (d c : ℝ) :
    ∃ B : M.Even →L[ℝ] H.Even, ∀ s,
      EqOn (H.function (B s))
        (fun x => fderiv ℝ (rep M hr s) x (d • x) + c * rep M hr s x) (disk n R) := by
  apply disk_operator H hr
  · intro s v t x hx
    have hc (z : M.Even) := (rep4 hr z).c3.c2
    have hv : C2 R (rep M hr s + t • rep M hr v) :=
      fun _ hz => (hc s _ hz).add ((hc v _ hz).const_smul t)
    simp [disk_deriv_eq hr.pos hx ((hc _).diff hx) (hv.diff hx) (rep_add hr s v t),
      rep_add hr s v t hx,D_linear_comb (hc s _ hx) (hc v _ hx)]
    ring
  · intro s x hx
    dsimp only
    rw [rep_even hr s x hx,← inner_gradient_left,even_grad hr.pos (rep4 hr s).c3.c2
      (rep_even hr s) hx,smul_neg,inner_neg_neg,inner_gradient_left]
  intro C
  have hu := uniform_rep hr (s:=fun z : closedBall (0:M.Even) C => z.val)
    (C:=C) (fun z => mem_closedBall_zero_iff.mp z.2)
  have hh := uniform_D hr (fun z : closedBall (0:M.Even) C => (rep4 hr z.val).c3.c2) hu
  exact (hh.prod ((uniform_radial hr 3 d).prod hu.down)).post
    (P:=fun z : Form n × E n × ℝ => z.1 z.2.1 + c * z.2.2) (by fun_prop)

theorem second_exists (M : HolderModel n R α 4 ℝ) (N : HolderModel n R α 2 ℝ)
    (H : HolderModel n R α 3 ℝ) (hr : RangeCondition R α)
    (ha : Regular R α 2 A) (he : ∀ x ∈ disk n R, A (-x) = A x) (d c : ℝ) :
    ∃ B : M.Even →L[ℝ] Input N H, IsSecond A d c B := by
  obtain ⟨B,hB⟩ := second_interior M N hr ha he
  obtain ⟨F,hF⟩ := second_boundary M H hr d c
  refine ⟨B.prod (H.trace ∘L F),?_,?_⟩
  · intro s u hu h x hx
    have hi := (rep_eq hr s).symm.trans h
    exact (hB s hx).trans (congrArg (A x)
      (disk_Hess_eq hr.pos (rep4 hr s).c3.c2 hu.c3.c2 hi hx))
  intro s u hu h x
  have hx := mem_disk.mpr x.2.le
  have hi := (rep_eq hr s).symm.trans h
  refine ((H.atRim_apply x (F s)).trans (hF s hx)).trans ?_
  dsimp only
  rw [disk_deriv_eq hr.pos hx ((rep4 hr s).c3.c2.diff hx) (hu.c3.c2.diff hx) hi,hi hx]

end CapillaryLp.DiskSpace.LLN
