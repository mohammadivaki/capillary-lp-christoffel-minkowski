import CapillaryLp.LLNCompactValue
import CapillaryLp.LLNFredholm
import CapillaryLp.LLNKernelNorm

/-! # Operators controlled by a lower Hölder norm -/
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

theorem norm_even (B : HolderModel n R α m ℝ) (hr : RangeCondition R α)
    {z : ι → B.Even} (hu : UniformRegular R α m (fun i => B.function (z i))) :
    ∃ C : ℝ, ∀ i, ‖z i‖ ≤ C := by
  let N := build n R α m ℝ
  obtain ⟨P,hP⟩ := B.lowerMap N hr le_rfl
  obtain ⟨Q,hQ⟩ := N.lowerMap B hr le_rfl
  obtain ⟨C,hC⟩ := uniform_build_norm (X:=ℝ) (m:=m) (α:=α) hr.pos
    (v:=fun i => (P (z i)).val) (hu.congr fun i => (hP _).symm)
  refine ⟨‖Q‖*C,fun i => ?_⟩
  have he := B.ext_even hr.pos ((hQ (P (z i))).trans (hP (z i)))
  exact (congrArg norm he.symm).le.trans ((Q.le_opNorm _).trans
    (mul_le_mul_of_nonneg_left (hC i) (norm_nonneg _)))

theorem norm_trace (B : HolderModel n R α m ℝ) (hr : RangeCondition R α)
    {z : ι → B.Boundary} {V : ι → E n → ℝ} (h : UniformRegular R α m V)
    (he : ∀ i, ∀ x : Rim n R, B.boundaryAt x (z i) = V i x) :
    ∃ C : ℝ, ∀ i, ‖z i‖ ≤ C := by
  have hh := h.symmetric
  have hf (i : ι) : EvenOn R (evenPart (V i)) := fun x _ => by simp [evenPart,add_comm]
  choose y hy using fun i => B.of_even hr.low (hh.regular i) (hf i)
  obtain ⟨C,hC⟩ := norm_even B hr (z:=y) (hh.congr fun i => (hy i).symm)
  refine ⟨‖B.trace‖*C,fun i => ?_⟩
  have hv : B.trace (y i) = z i := by
    refine B.boundary_ext fun x => ?_
    obtain ⟨w,hw⟩ := B.trace_onto (z i)
    let x' : Rim n R := ⟨-x.val,by rw [norm_neg,x.property]⟩
    have h₀ (b : Rim n R) : B.function w b = V i b := by
      rw [← B.atRim_apply,← B.boundaryAt_trace,hw,he]
    have hx := mem_disk.mpr x.2.le
    have h' : V i (-x.val) = V i x.val := (h₀ x').symm.trans ((B.parity w x hx).trans (h₀ x))
    rw [B.boundaryAt_trace,B.atRim_apply,hy i hx,evenPart,h',he]
    ring
  rw [← hv]
  exact (B.trace.le_opNorm _).trans (mul_le_mul_of_nonneg_left (hC i) (norm_nonneg _))

end LLN

end CapillaryLp.DiskSpace
