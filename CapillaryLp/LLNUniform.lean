import CapillaryLp.LLNKernel
import CapillaryLp.LLNCommon

/-! # The uniform fourth-order isomorphism for the coefficients of Section 6 -/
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

theorem oblique_bound (hn : 2 ≤ n) (hr : RangeCondition R α) (hd : 0 < d) :
    ObliqueBound n R α d := by
  intro I A l b hl hb hell hA ha U V hu hur hf hg he
  exact Oblique.estimate_four hn hr hd hl hb (A:=fun _ : I => A) (fun _ => hell)
    (UniformRegular.fixed hA hr.low) (fun _ => ha) hu hur hf hg he

/-- A single threshold suffices for the family of even coefficients. -/
theorem uniform_iso (hn : 2 ≤ n) (hr : RangeCondition R α) (hd : 0 < d) :
    UniformIso n R α d := by
  intro I A l b hl hb hA he hell M G L
  obtain ⟨t₀,ht,hi⟩ := eventual_injective M G L hn hr hd hl hb hA he hell
  refine ⟨t₀,ht,fun t h i Q hQ => ?_⟩
  exact fourth_of_injective hn hr hd (oblique_bound hn hr hd) hl hb (hell i)
    (hA.regular i) (he i) hQ (hi t h i Q hQ)

theorem common_shift (n : ℕ) (θ : ℝ) (α : ℝ≥0) : CommonShift n θ α := by
  apply commonShift_of_uniform
  intro hn hθ hr
  exact uniform_iso hn hr (inv_pos.mpr (Real.sin_pos_of_pos_of_lt_pi hθ.1 (Wide.of_acute hθ).2))

end LLN

end CapillaryLp.DiskSpace
