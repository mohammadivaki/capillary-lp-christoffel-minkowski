import CapillaryLp.LLNObliqueAlgebra

/-! # Differentiating the equation along a vector field -/
noncomputable section
open Set Metric Filter Topology TauCeti
open scoped NNReal RealInnerProductSpace ContDiff Matrix.Norms.Elementwise

namespace CapillaryLp.DiskSpace.LLN.Oblique

variable {ι : Type} {n m : ℕ} {R l L : ℝ} {α : ℝ≥0} {x : E n}
    {A : ι → E n → DualMat n} {U : ι → E n → ℝ} {V : E n → E n}

theorem field_two (hu : ∀ i, C3 R (U i)) (hv : Smooth R V) (i : ι) :
    C2 R (fieldD V U i) :=
  fun x hx => ((hu i x hx).fderiv_right (m:=2) (by norm_num)).clm_apply
    ((hv x hx).of_le (by simp))

theorem uniform_comm (hr : RangeCondition R α) (hu : ∀ i, C3 R (U i))
    (hU : UniformRegular R α (m+2) U) (hv : Smooth R V) :
    UniformRegular R α m (comm V U) := by
  have hc := fun i => (hu i).c2
  have hg := uniform_D hr hc hU.down
  have hh := uniform_D2 hr hc hU
  have hd := UniformRegular.of_smooth (ι:=ι) hr (smooth_d hv) m
  have he := UniformRegular.of_smooth (ι:=ι) hr (smooth_d (smooth_d hv)) m
  apply UniformRegular.clm hr
  intro a
  apply UniformRegular.clm hr
  intro b
  refine ((((hh.eval a).ap (hd.eval b)).add ((hh.eval b).ap (hd.eval a))).add
    (hg.ap ((he.eval a).eval b))).congr ?_
  intro i x hx
  change _ = D2 (fun y => fderiv ℝ (U i) y (V y)) x a b - D3 (U i) x (V x) a b
  rw [D2_field (hu i x hx) ((hv x hx).of_le (by simp)),add_sub_cancel_left]

theorem uniform_trace (hr : RangeCondition R α) (hA : UniformRegular R α m A)
    (hu : ∀ i, C2 R (U i)) (hU : UniformRegular R α (m+2) U) :
    UniformRegular R α m (principalTrace A U) :=
  UniformRegular.ap (X:=Mat n) (Y:=ℝ) hA ((uniform_D2 hr hu hU).linear (matOf n))

theorem field_trace (hr : RangeCondition R α)
    (ha : ∀ i, ContDiff ℝ 2 (A i)) (hA : UniformRegular R α (m+1) A)
    (hu : ∀ i, C3 R (U i)) (hU : UniformRegular R α (m+2) U)
    (hf : UniformRegular R α (m+1) (principalTrace A U)) (hv : Smooth R V) :
    UniformRegular R α m (principalTrace A (fieldD V U)) := by
  have hd (i : ι) (x : E n) := (ha i).differentiable (by simp) x
  have hc (i : ι) (x : E n) (hx : x ∈ disk n R) :=
    (cd3_Hess (hu i x hx)).differentiableAt (by simp)
  have hV := UniformRegular.of_smooth (ι:=ι) hr hv m
  have h₁ := (hf.diff hr.pos (fun i x hx => (hd i x).clm_apply (hc i x hx))).ap hV
  have h₂ : UniformRegular R α m (fieldD V A) := by
    exact @UniformRegular.ap ι n R α (E n) (DualMat n) _ _ _ _ m _ _ _ (inferInstanceAs (FiniteDimensional ℝ (DualMat n))) (hA.diff hr.pos (fun i x _ => hd i x)) hV
  have h₃ := uniform_trace hr h₂ (fun i => (hu i).c2) hU
  have h₄ := UniformRegular.ap (X:=Mat n) (Y:=ℝ) hA.down
    ((uniform_comm hr hu hU hv).linear (matOf n))
  refine ((h₁.sub h₃).add h₄).congr ?_
  intro i x hx
  have he : fieldD V (principalTrace A U) i x = A i x (matOf n (D3 (U i) x (V x))) +
      principalTrace (fieldD V A) U i x := by
    change fderiv ℝ (fun y => A i y (Hess (U i) y)) x (V x) = _
    refine (congrArg (fun L : E n →L[ℝ] ℝ => L (V x))
      (fderiv_clm_apply (hd i x) (hc i x hx))).trans ?_
    exact congrArg (fun M => A i x M + principalTrace (fieldD V A) U i x)
      (D_Hess (hu i x hx) (V x))
  change fieldD V (principalTrace A U) i x - principalTrace (fieldD V A) U i x +
    A i x (matOf n (comm V U i x)) = _
  rw [he,add_sub_cancel_right,comm,map_sub,matOf_Hess,map_sub]
  change A i x (matOf n (D3 (U i) x (V x))) + (A i x (Hess (fieldD V U i) x) -
    A i x (matOf n (D3 (U i) x (V x)))) = A i x (Hess (fieldD V U i) x)
  ring

theorem uniform_subtrace {W : ι → E n → ℝ} (hu : ∀ i, C2 R (U i)) (hw : ∀ i, C2 R (W i))
    (h : UniformRegular R α m (principalTrace A U))
    (h' : UniformRegular R α m (principalTrace A W)) :
    UniformRegular R α m (principalTrace A (fun i => U i - W i)) := by
  refine (h.sub h').congr ?_
  intro i x hx
  simp only [principalTrace,Hess_sub (hu i x hx) (hw i x hx),map_sub]

theorem uniform_field (hr : RangeCondition R α) (hu : ∀ i, C2 R (U i))
    (hU : UniformRegular R α (m+1) U) (hv : Smooth R V) :
    UniformRegular R α m (fieldD V U) :=
  (uniform_D hr hu hU).ap (UniformRegular.of_smooth hr hv m)

end CapillaryLp.DiskSpace.LLN.Oblique
