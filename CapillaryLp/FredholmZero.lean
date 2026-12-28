import TauCeti.Analysis.Fredholm.CompactPerturbation

/-! # The Fredholm index in Lemma 6.1 -/

namespace CapillaryLp.LLN

variable {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] {B D : X →L[ℝ] Y}

/-- The range is closed, and the kernel and cokernel have the same finite dimension. -/
structure FredholmZero (D : X →L[ℝ] Y) : Prop where
  fredholm : D.IsFredholm
  index_eq_zero : D.index = 0

/-- The shifted operator B is an isomorphism. The compact perturbation D - B
preserves the Fredholm index. -/
theorem fredholm_zero [CompleteSpace X] [CompleteSpace Y] (hb : B.IsInvertible)
    (hc : IsCompactOperator (B - D)) : FredholmZero D := by
  have h : IsCompactOperator (D - B) := by
    simpa only [← FunLike.coe_neg, neg_sub] using hc.neg
  have hd := hb.isFredholm.add_of_isCompactOperator h
  have hindex := ContinuousLinearMap.index_add_of_isCompactOperator hb.isFredholm h
  rw [add_sub_cancel] at hd hindex
  exact ⟨hd, hindex.trans (B.index_eq_zero_of_bijective hb.bijective)⟩

/-- At index zero a trivial kernel implies surjectivity. -/
theorem FredholmZero.isInvertible (h : FredholmZero D) (hi : Function.Injective D) :
    D.IsInvertible :=
  h.fredholm.isInvertible_of_injective_of_index_eq_zero hi h.index_eq_zero

end CapillaryLp.LLN
