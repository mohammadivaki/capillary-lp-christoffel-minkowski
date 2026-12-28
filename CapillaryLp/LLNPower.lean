import CapillaryLp.FrozenOperator

/-! # The prescribed power on the full closure of the domain -/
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

variable {M : HolderModel n R α 4 ℝ} {N : HolderModel n R α 2 ℝ}
    {J : HolderModel n R α 3 ℝ} {k : ℕ} {φ : E n → ℝ} {p q θ c δ C : ℝ}

namespace LLN
variable {O : Operators M N k}

theorem power_compact_closure (H : FamilySystem O J p φ) (hc : 0 < c)
    (hφ : Smooth R φ) (hp : Positive R φ) (he : EvenOn R φ) (C δ : ℝ) :
    IsCompact (closure (H.power '' (Icc 1 p ×ˢ closure (O.domain C c δ)))) := by
  obtain ⟨L,hL⟩ := M.lowerMap N O.range (by decide)
  obtain ⟨y,hy⟩ := N.of_even O.range.low (regular_smooth O.range.high.le hφ 2) he
  obtain ⟨W,hW⟩ := N.power_exists O.range
  obtain ⟨A,hA⟩ := N.bilinear O.range
  have hy' : Positive R (N.function y) := fun x hx => by rw [hy hx]; exact hp _ hx
  let S := closure (L '' closure (O.domain C c δ))
  have hs : IsCompact S := M.lower_compact N O.range (by decide) (S:=closure (O.domain C c δ)) (B:=C)
    (fun z hz => (Operators.closed_bounds hz).1) hL
  have hl (z) (hz : z ∈ S) : Positive R (N.function z) := by
    intro x hx
    let a : disk n R := ⟨x,hx⟩
    have hh : c ≤ 2 * N.atPoint a z := by
      refine closure_minimal (s:=L '' closure (O.domain C c δ))
        (t:={z | c ≤ 2 * N.atPoint a z}) ?_
        (isClosed_le continuous_const (continuous_const.mul (N.atPoint a).continuous)) hz
      rintro _ ⟨w,hw,rfl⟩
      change c ≤ 2 * N.atPoint a (L w)
      rw [N.atPoint_apply,hL w hx]
      exact ((Operators.closed_bounds hw).2 x hx).1
    rw [N.atPoint_apply] at hh
    change c ≤ 2 * N.function z x at hh
    linarith
  let f (z : ℝ × N.Even) := (z.1-1,z.2)
  let g (z : ℝ × N.Even) := ((z.1 + (k:ℝ) - 1) / (p + k - 1),y)
  let B (z : ℝ × N.Even) := A (W (f z)) (W (g z))
  have hB : ContinuousOn B (Icc 1 p ×ˢ S) := by
    intro t ht
    have hf : Continuous f := (continuous_fst.sub continuous_const).prodMk continuous_snd
    have hg : Continuous g := by unfold g; fun_prop
    have h₁ := (hW.smooth (f t) (hl t.2 ht.2)).continuousAt.comp (f:=f) hf.continuousAt
    have h₂ := (hW.smooth (g t) hy').continuousAt.comp (f:=g) hg.continuousAt
    exact ((A.continuous.continuousAt.comp h₁).clm_apply h₂).continuousWithinAt
  have hk := (isCompact_Icc.prod hs).image_of_continuousOn hB
  refine hk.of_isClosed_subset isClosed_closure (closure_minimal ?_ hk.isClosed)
  rintro _ ⟨⟨q,z⟩,⟨hq,hz⟩,rfl⟩
  have hz' : L z ∈ S := subset_closure ⟨z,hz,rfl⟩
  refine ⟨(q,L z),⟨hq,hz'⟩,N.ext_even O.range.pos fun x hx => ?_⟩
  rw [H.rhs.apply q z (FamilySystem.closed_pos hc hz) hx]
  unfold B
  rw [hA _ _ hx]
  simp only [f,g,hW.apply _ _ (hl _ hz') hx,hW.apply _ _ hy' hx,hL z hx,hy hx,psi]

end LLN

end CapillaryLp.DiskSpace
