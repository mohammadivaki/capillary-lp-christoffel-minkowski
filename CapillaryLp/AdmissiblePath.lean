import CapillaryLp.Interpolation

/-! # A path satisfying the two structural inequalities -/
noncomputable section

open Set Metric Filter Topology
open scoped RealInnerProductSpace ContDiff

namespace CapillaryLp

variable {n : ℕ} {R : ℝ} {u v : E n → ℝ} {x y : E n}
variable {k : ℕ} {a b t p q θ : ℝ} {φ f g : E n → ℝ}

theorem interpolate_datum (hR : 0 < R) (hk : 1 ≤ k) (hkn : k ≤ n) (hp : 1 ≤ p)
    (ht : t ∈ Icc (0:ℝ) 1) (hf : Positive R f) (hd : ContDiff ℝ ∞ f)
    (hc : ConvexDatum R (lift f)) :
    ConvexDatum R (lift (transform k (exponent p t) (interpolate k p f t))) := by
  apply (blend_datum (initial_pos hkn) ht hc).congr hR
  · intro x hx
    refine cd_lift (cd_transform ?_ (interpolate_pos hkn ht hf _ hx) _ _)
    have he := (interpolate_near hkn ht hf hd hx p).self_of_nhds
    exact (he.of_le (by simp : (2:WithTop ℕ∞) ≤ ∞)).comp
      (g:=Function.uncurry (interpolate k p f)) x (contDiffAt_const.prodMk contDiffAt_id)
  · intro x hx
    rw [lift,lift,interpolate,transform_recover hk (exponent_range hp ht).1
      (blend_pos (initial_pos hkn) ht hf x hx)]

theorem interpolate_continuation (hR : 0 < R) (hk : 1 ≤ k) (hkn : k ≤ n) (hp : 1 ≤ p)
    (hd : ContDiff ℝ ∞ f) (hf : Positive R f) (he : EvenOn R f) (hc : ConvexDatum R (lift f)) :
    DiskSpace.Continuation R k p (exponent p) (interpolate k p f) where
  compact := isCompact_Icc
  range := fun _ ht => exponent_range hp ht
  exponent := fun _ _ => ((exponent_cd p).of_le (by simp : (2:WithTop ℕ∞) ≤ ∞)).contDiffAt
  data := fun _ ht _ hx => (interpolate_near hkn ht hf hd hx p).self_of_nhds.of_le (by simp)
  pos := fun _ ht => interpolate_pos hkn ht hf
  smooth := exponent_cd p
  joint := fun _ ht _ hx => interpolate_near hkn ht hf hd hx p
  even := fun _ _ => interpolate_even he _ _ _
  convex := fun _ ht => interpolate_datum hR hk hkn hp ht hf hd hc
  start := by
    rw [interpolate_start hk hkn p R,show exponent p 0 = 1 by simp [exponent]]
    exact ⟨model R,model_smooth _,model_even n _,model_solves n k _ hR⟩

theorem smooth_transformed (hR : 0 < R) (hd : Smooth R φ) (hp : Positive R φ)
    (he : EvenOn R φ) (hc : ConvexDatum R (lift (transform k p φ))) :
    ∃ f, ContDiff ℝ ∞ f ∧ Positive R f ∧ EvenOn R f ∧
      ConvexDatum R (lift f) ∧ EqOn f (transform k p φ) (disk n R) := by
  have ht : Smooth R (transform k p φ) := fun x hx =>
    (hd _ hx).rpow_const_of_ne (hp x hx).ne'
  obtain ⟨f,hf,heq⟩ := extend_disk (f:=transform k p φ) (m:=⊤) hR (fun x hx => (ht _ hx).contDiffWithinAt)
  refine ⟨f,hf,fun x hx => (Real.rpow_pos_of_pos (hp x hx) _).trans_eq (heq hx).symm,?_,?_,heq⟩
  · intro x hx
    rw [heq (show -x ∈ disk n R by simpa using hx),heq hx,transform,transform,he _ hx]
  · refine hc.congr hR (fun _ _ => cd_lift
      ((hf.of_le (by simp : (2:WithTop ℕ∞) ≤ ∞)).contDiffAt)) ?_
    intro x hx
    rw [lift,lift,heq hx]

end CapillaryLp

