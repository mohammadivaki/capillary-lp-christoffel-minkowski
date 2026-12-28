import CapillaryLp.FrozenOperator
import CapillaryLp.LLNFormulaTrace
import CapillaryLp.LLNFormulaLinear

/-! # Evaluation of linear differential operators on the closed ball -/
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

opaque extension (B : HolderModel n R α m ℝ) (hr : RangeCondition R α) (s : B.Even) :
    {u : E n → ℝ // ContDiff ℝ m u ∧ EqOn (B.function s) u (disk n R)} :=
  ⟨_,((B.function_reg s).extension hr.pos hr.low).choose_spec.1,
    ((B.function_reg s).extension hr.pos hr.low).choose_spec.2.1.symm⟩

def rep (B : HolderModel n R α m ℝ) (hr : RangeCondition R α) (s : B.Even) : E n → ℝ :=
  (extension B hr s).val

theorem rep_cd (hr : RangeCondition R α) (s : B.Even) :
    ContDiff ℝ m (rep B hr s) :=
  (extension B hr s).property.1

theorem rep_eq (hr : RangeCondition R α) (s : B.Even) :
    EqOn (B.function s) (rep B hr s) (disk n R) :=
  (extension B hr s).property.2

theorem rep_even (hr : RangeCondition R α) (s : B.Even) : EvenOn R (rep B hr s) := by
  intro x hx
  rw [← rep_eq hr s hx,← rep_eq hr s (show -x ∈ disk n R by simpa using hx),B.parity s x hx]

theorem rep_add (hr : RangeCondition R α) (s v : B.Even) (c : ℝ) :
    EqOn (rep B hr (s + c • v)) (rep B hr s + c • rep B hr v) (disk n R) := by
  intro x hx
  simp only [← rep_eq hr _ hx,Pi.add_apply,Pi.smul_apply,← B.atPoint_apply ⟨x,hx⟩,map_add,map_smul]

theorem uniform_rep (hr : RangeCondition R α) {s : ι → B.Even} {C : ℝ}
    (hs : ∀ i, ‖s i‖ ≤ C) : UniformRegular R α m (fun i => rep B hr (s i)) :=
  (UniformRegular.even_bound B hr hs).congr (fun _ => rep_eq hr _)

theorem disk_operator [CompleteSpace X] (B : HolderModel n R α m ℝ)
    (hr : RangeCondition R α) (F : X → E n → ℝ)
    (hl : ∀ s v (c : ℝ), EqOn (F (s + c • v)) (F s + c • F v) (disk n R))
    (he : ∀ s, EvenOn R (F s))
    (hb : ∀ C : ℝ, UniformRegular R α m (fun s : closedBall (0:X) C => F s.val)) :
    ∃ D : X →L[ℝ] B.Even, ∀ s, EqOn (B.function (D s)) (F s) (disk n R) := by
  obtain ⟨_,K,hK⟩ := (hb 1).uniform
  have hp (x : disk n R) : ∃ f : X →L[ℝ] ℝ, ∀ s, f s = F s x := by
    have ha (s v : X) (c : ℝ) : F (s + c • v) x = F s x + c • F v x := hl s v c x.2
    have hz : F 0 x = 0 := by simpa using ha 0 0 1
    let l : X →ₗ[ℝ] ℝ := {
      toFun := fun s => F s x
      map_add' := fun s v => by simpa only [one_smul] using ha s v 1
      map_smul' := fun c s => by simpa only [zero_add,hz,RingHom.id_apply] using ha 0 s c }
    have hbound (s : X) : ‖l s‖ ≤ K * ‖s‖ := by
      by_cases h : s = 0
      · simp [h]
      have hs : ‖s‖⁻¹ • s ∈ closedBall (0:X) 1 := by
        simp [norm_smul,inv_mul_cancel₀ (norm_ne_zero_iff.mpr h)]
      have h' : ‖l (‖s‖⁻¹ • s)‖ ≤ K := (hK ⟨_,hs⟩).2 _ x.2
      rw [map_smul,norm_smul,norm_inv,Real.norm_of_nonneg (norm_nonneg _),
        inv_mul_le_iff₀ (norm_pos_iff.mpr h),mul_comm] at h'
      exact h'
    exact ⟨l.mkContinuous K hbound,fun _ => rfl⟩
  choose D hD using hp
  have hh (s : X) (v : B.Even) :
      (∀ x, D x s = B.atPoint x v) ↔ EqOn (B.function v) (F s) (disk n R) := by
    simp only [hD,atPoint_apply]
    exact ⟨fun h x hx => (h ⟨x,hx⟩).symm,fun h i => (h i.2).symm⟩
  have h (s : X) : ∃! v, ∀ x, D x s = B.atPoint x v := by
    have hu : Regular R α m (F s) := (hb ‖s‖).regular ⟨s,by simp⟩
    obtain ⟨v,hv⟩ := B.of_even hr.low hu (he s)
    exact ⟨v,(hh s v).mpr hv,fun w hw => B.ext_even hr.pos (((hh s w).mp hw).trans hv.symm)⟩
  obtain ⟨U,hU⟩ := relation_map D B.atPoint h
  exact ⟨U,fun s => (hh _ _).mp (hU s)⟩

end LLN

end CapillaryLp.DiskSpace
