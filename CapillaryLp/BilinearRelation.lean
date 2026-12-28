import CapillaryLp.ClosedRelation

/-! # Continuous operators determined by scalar evaluations -/
noncomputable section

open Set Metric Filter Topology TauCeti
open scoped NNReal RealInnerProductSpace ContDiff

namespace CapillaryLp.DiskSpace

variable {ι : Type} {n : ℕ} {R : ℝ} {α : ℝ≥0} {x y : E n}
    {X Y Z : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {f f' : E n → X} {g : E n → Y} {D : E n → E n →L[ℝ] X} {m j : ℕ}
    {u v : E n → ℝ} {a b : E n}

theorem relation_map [CompleteSpace X] [CompleteSpace Y]
    (P : ι → X →L[ℝ] ℝ) (Q : ι → Y →L[ℝ] ℝ)
    (hp : ∀ x, ∃! y, ∀ i, P i x = Q i y) :
    ∃ L : X →L[ℝ] Y, ∀ x i, P i x = Q i (L x) := by
  let G := relation P Q
  let _ : CompleteSpace G := (relation_closed P Q).completeSpace_coe
  let p : G →L[ℝ] X := ContinuousLinearMap.fst ℝ X Y ∘L G.subtypeL
  let q : G →L[ℝ] Y := ContinuousLinearMap.snd ℝ X Y ∘L G.subtypeL
  have he (z : G) : ∀ i, P i (p z) = Q i (q z) := (mem_relation P Q _).mp z.property
  have hi : Function.Injective p := by
    intro x y h
    exact Subtype.ext (Prod.ext h ((hp (p y)).unique (h ▸ he x) (he y)))
  have hs : Function.Surjective p := by
    intro x
    obtain ⟨y,hy,_⟩ := hp x
    exact ⟨⟨(x,y),(mem_relation P Q _).mpr hy⟩,rfl⟩
  let A := ContinuousLinearEquiv.ofBijective p (LinearMap.ker_eq_bot.mpr hi) (LinearMap.range_eq_top.mpr hs)
  refine ⟨q ∘L A.symm.toContinuousLinearMap,fun x i => ?_⟩
  have h := he (A.symm x) i
  rw [show p (A.symm x) = x from A.apply_symm_apply x] at h
  exact h

theorem relation_bilinear [CompleteSpace X] [CompleteSpace Y] [CompleteSpace Z]
    (P : ι → X →L[ℝ] Y →L[ℝ] ℝ) (Q : ι → Z →L[ℝ] ℝ)
    (hp : ∀ x y, ∃! z, ∀ i, P i x y = Q i z) :
    ∃ L : X →L[ℝ] Y →L[ℝ] Z, ∀ x y i, P i x y = Q i (L x y) := by
  let A (p : Y × ι) := ContinuousLinearMap.apply ℝ ℝ p.1 ∘L P p.2
  let B (p : Y × ι) := Q p.2 ∘L ContinuousLinearMap.apply ℝ Z p.1
  have hex (x : X) : ∃! L, ∀ p : Y × ι, A p x = B p L := by
    obtain ⟨L,hL⟩ := relation_map (fun i => P i x) Q (hp x)
    refine ⟨L,fun p => hL p.1 p.2,fun M hM => ?_⟩
    exact ContinuousLinearMap.ext fun y => (hp x y).unique (fun i => hM (y,i)) (hL y)
  obtain ⟨L,hL⟩ := relation_map A B hex
  exact ⟨L,fun x y i => hL x (y,i)⟩

end CapillaryLp.DiskSpace

