import CapillaryLp.BoundarySpace
import CapillaryLp.ClosedAlgebra

/-! # A linear isomorphism defined by pointwise equations -/
noncomputable section

open Set Metric Filter Topology TauCeti
open scoped NNReal RealInnerProductSpace ContDiff

namespace CapillaryLp.DiskSpace

variable {ι : Type} {n : ℕ} {R : ℝ} {α : ℝ≥0} {x y : E n}
    {X Y Z : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {f f' : E n → X} {g : E n → Y} {D : E n → E n →L[ℝ] X} {m j : ℕ}
    {u v : E n → ℝ} {a b : E n}


variable (P : ι → X →L[ℝ] ℝ) (Q : ι → Y →L[ℝ] ℝ)

def relation : Submodule ℝ (X × Y) :=
  ⨅ i : ι, LinearMap.ker
    ((P i ∘L ContinuousLinearMap.fst ℝ X Y) - (Q i ∘L ContinuousLinearMap.snd ℝ X Y)).toLinearMap

theorem mem_relation (z : X × Y) : z ∈ relation P Q ↔ ∀ i, P i z.1 = Q i z.2 := by
  simp [relation,Submodule.mem_iInf,sub_eq_zero]

theorem relation_closed : IsClosed (relation P Q : Set (X × Y)) := by
  rw [show (relation P Q : Set (X × Y)) = ⋂ i, {z | P i z.1 = Q i z.2} by
    ext; simp [mem_relation]]
  exact isClosed_iInter fun i => isClosed_eq ((P i).continuous.comp continuous_fst)
    ((Q i).continuous.comp continuous_snd)

theorem relation_iso [CompleteSpace X] [CompleteSpace Y]
    (hp : ∀ x, ∃! y, ∀ i, P i x = Q i y)
    (hq : ∀ y, ∃! x, ∀ i, P i x = Q i y) :
    ∃ L : X ≃L[ℝ] Y, ∀ x i, P i x = Q i (L x) := by
  let G := relation P Q
  let _ : CompleteSpace G := (relation_closed P Q).completeSpace_coe
  let p : G →L[ℝ] X := ContinuousLinearMap.fst ℝ X Y ∘L G.subtypeL
  let q : G →L[ℝ] Y := ContinuousLinearMap.snd ℝ X Y ∘L G.subtypeL
  have he (z : G) : ∀ i, P i (p z) = Q i (q z) := (mem_relation P Q _).mp z.property
  have hi : Function.Injective p := by
    intro x y h
    exact Subtype.ext (Prod.ext h ((hp (p y)).unique (h ▸ he x) (he y)))
  have hj : Function.Injective q := by
    intro x y h
    exact Subtype.ext (Prod.ext ((hq (q y)).unique (h ▸ he x) (he y)) h)
  have hs : Function.Surjective p := by
    intro x
    obtain ⟨y,hy,_⟩ := hp x
    exact ⟨⟨(x,y),(mem_relation P Q _).mpr hy⟩,rfl⟩
  have ht : Function.Surjective q := by
    intro y
    obtain ⟨x,hx,_⟩ := hq y
    exact ⟨⟨(x,y),(mem_relation P Q _).mpr hx⟩,rfl⟩
  let A := ContinuousLinearEquiv.ofBijective p (LinearMap.ker_eq_bot.mpr hi) (LinearMap.range_eq_top.mpr hs)
  let B := ContinuousLinearEquiv.ofBijective q (LinearMap.ker_eq_bot.mpr hj) (LinearMap.range_eq_top.mpr ht)
  refine ⟨A.symm.trans B,fun x i => ?_⟩
  have h := he (A.symm x) i
  rw [show p (A.symm x) = x from A.apply_symm_apply x] at h
  exact h


end CapillaryLp.DiskSpace

