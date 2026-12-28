import CapillaryLp.IndexInitial
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-! # The derivative at a zero of a preconditioned equation -/
noncomputable section

open Set Metric Filter Topology Dynamics

namespace CapillaryLp.Index

variable {X Y Z : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {U : Set X} {I : Set ℝ} {F : ℝ × X → Y} {A : ℝ × X → X}
    {p q : ℝ} {x x₀ : X}

theorem derivative_at_zero {f : X → Y} {D : X →L[ℝ] Y} {L : X → Y →L[ℝ] Z}
    (hf : HasFDerivAt f D x) (hz : f x = 0) (hc : ContinuousAt L x) :
    HasFDerivAt (fun z => L z (f z)) (L x ∘L D) x := by
  let g (z : X) := (L z - L x) (f z)
  have hg : HasFDerivAt g (0 : X →L[ℝ] Z) x := by
    rw [hasFDerivAt_iff_isLittleO]
    simp [g]
    refine Asymptotics.IsLittleO.trans_isBigO (g:=f) ?_ (by simpa only [hz,sub_zero] using hf.isBigO_sub)
    apply Asymptotics.IsLittleO.of_bound
    intro c h
    filter_upwards [Metric.continuousAt_iff'.mp hc c h] with z hp
    rw [dist_eq_norm] at hp
    exact ((L z-L x).le_opNorm _).trans (mul_le_mul_of_nonneg_right hp.le (norm_nonneg _))
  have hd := hg.add ((L x).hasFDerivAt.comp x hf)
  have he : (g + (L x) ∘ f) = fun z => L z (f z) := by
    funext z
    simp [g]
  rwa [he,zero_add] at hd

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The order-two reference operator and the boundary map form a single isomorphism. -/
structure Reference (X Y Z : Type) [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup Z] [NormedSpace ℝ Z] where
  D : X →L[ℝ] Y
  B : X →L[ℝ] Z
  iso : (D.prod B).IsInvertible

namespace Reference

variable (T : Reference X Y Z)

def solve : Y →L[ℝ] X := (T.D.prod T.B).inverse ∘L ContinuousLinearMap.inl ℝ Y Z

theorem data (y : Y) : (T.D (T.solve y),T.B (T.solve y)) = (y,0) :=
  T.iso.self_apply_inverse (y,0)

theorem left (y : Y) : T.D (T.solve y) = y := congrArg Prod.fst (T.data y)

theorem right (y : Y) : T.B (T.solve y) = 0 := congrArg Prod.snd (T.data y)

theorem project (hx : T.B x = 0) : T.solve (T.D x) = x := by
  apply T.iso.injective
  change (T.D (T.solve (T.D x)),T.B (T.solve (T.D x))) = (T.D x,T.B x)
  rw [T.data,hx]

def proj : X →L[ℝ] X := T.solve ∘L T.D

def step (F : ℝ × X → Y) (J : Y →L[ℝ] V) (L : X → Y →L[ℝ] V) (z : ℝ × X) : X :=
  T.solve (T.D z.2 - (L z.2).inverse (J (F z)))

variable {J : Y →L[ℝ] V} {L : X → Y →L[ℝ] V}

theorem step_fixed (hj : J.IsInvertible) (hl : (L x).IsInvertible) :
    T.step F J L (q,x) = x ↔ F (q,x) = 0 ∧ T.B x = 0 := by
  constructor
  · intro h
    have hh := congrArg T.D h
    simp only [step,T.left,sub_eq_self] at hh
    exact ⟨hj.injective ((hl.inverse.injective (hh.trans (map_zero _).symm)).trans
      (map_zero _).symm),by rw [← h,step,T.right]⟩
  rintro ⟨h,hb⟩
  simp only [step,h,map_zero,sub_zero,T.project hb]

theorem step_derivative [CompleteSpace Y] (hj : J.IsInvertible)
    (hl : L x₀ = J) (hc : ContinuousAt L x₀) (hz : F (1,x₀) = 0)
    (hf : HasFDerivAt (fun x => F (1,x)) T.D x₀) :
    HasFDerivAt (fun x => T.step F J L (1,x)) (0 : X →L[ℝ] X) x₀ := by
  have hi : (L x₀).IsInvertible := hl.symm ▸ hj
  have hd : ContinuousAt (fun x => (L x).inverse) x₀ :=
    (hi.contDiffAt_map_inverse (n:=0)).continuousAt.comp hc
  have ha := derivative_at_zero (J.hasFDerivAt.comp x₀ hf) (by simp [hz]) hd
  have he : (L x₀).inverse ∘L (J ∘L T.D) = T.D := by
    ext z
    simp only [hl,ContinuousLinearMap.comp_apply,hj.inverse_apply_self]
  simpa only [step,Function.comp_def,Pi.sub_apply,he,sub_self,ContinuousLinearMap.comp_zero] using
    T.solve.hasFDerivAt.comp x₀ (T.D.hasFDerivAt.sub ha)

end Reference

end CapillaryLp.Index
