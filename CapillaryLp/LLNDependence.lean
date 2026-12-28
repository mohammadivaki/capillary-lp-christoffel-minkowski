import CapillaryLp.LLNOperators
import CapillaryLp.LLNCoefficient
import CapillaryLp.BilinearRelation

/-! # Dependence of the shifted fourth-order operator on the coefficients -/

noncomputable section

open Set Metric Filter Topology TauCeti
open scoped NNReal RealInnerProductSpace ContDiff Matrix.Norms.Elementwise

namespace CapillaryLp.DiskSpace.LLN

open HolderModel

variable {n : ℕ} {R : ℝ} {α : ℝ≥0}
    {M : HolderModel n R α 4 ℝ} {G : HolderModel n R α 0 ℝ} {L : HolderModel n R α 1 ℝ}
    {d t : ℝ}

private abbrev Location (n : ℕ) (R : ℝ) :=
  ↥(disk n R) ⊕ Rim n R ⊕ Rim n R

private def outputAt (G : HolderModel n R α 0 ℝ) (L : HolderModel n R α 1 ℝ) :
    Location n R → Output G L →L[ℝ] ℝ
  | .inl x => G.atPoint x ∘L ContinuousLinearMap.fst ℝ _ _
  | .inr (.inl x) => L.boundaryAt x ∘L ContinuousLinearMap.fst ℝ _ _ ∘L
      ContinuousLinearMap.snd ℝ _ _
  | .inr (.inr x) => L.boundaryAt x ∘L ContinuousLinearMap.snd ℝ _ _ ∘L
      ContinuousLinearMap.snd ℝ _ _

private theorem outputAt_ext (hR : 0 < R) {v w : Output G L}
    (h : ∀ i, outputAt G L i v = outputAt G L i w) : v = w := by
  apply output_ext hR
  · intro x hx
    rw [← G.atPoint_apply ⟨x,hx⟩,← G.atPoint_apply ⟨x,hx⟩]
    exact h (.inl ⟨x,hx⟩)
  · intro x
    exact Prod.ext (h (.inr (.inl x))) (h (.inr (.inr x)))

private def atMatrix {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] (H : X) :
    (X →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ H

private def variablePart (t : ℝ) (u : E n → ℝ) :
    Location n R → Coeff n R α →L[ℝ] ℝ
  | .inl x => atMatrix (X:=Mat n) (Hess (lap u) x - t • Hess u x) ∘L
      coeff_eval x.val x.property
  | .inr (.inl x) => atMatrix (X:=Mat n) (matOf n (D3 u x (outward R x))) ∘L
      coeff_eval x.val (mem_disk.mpr x.property.le)
  | .inr (.inr _) => 0

private theorem coeff_zero {x : E n} (hx : x ∈ disk n R) : coeff (0 : Coeff n R α) x = 0 := by
  rw [← coeff_eval_apply x hx,map_zero]

private theorem variablePart_eq (hr : RangeCondition R α)
    (V : Coeff n R α → M.Even →L[ℝ] Output G L)
    (hv : ∀ a, IsP (coeff a) (fun x => d • x) t (V a))
    (a : Coeff n R α) (s : M.Even) (i : Location n R) :
    variablePart t (rep M hr s) i a = outputAt G L i ((V a - V 0) s) := by
  have hb (b : Coeff n R α) := (hv b).boundary s _ (rep4 hr s) (rep_eq hr s)
  have hc (b : Coeff n R α) := (hv b).first s _ (rep4 hr s) (rep_eq hr s)
  change _ = outputAt G L i (V a s - V 0 s)
  rw [map_sub]
  rcases i with x | x | x
  · change coeff_eval x.val x.property a (Hess (lap (rep M hr s)) x - t • Hess (rep M hr s) x) =
      G.atPoint x (V a s).1 - G.atPoint x (V 0 s).1
    rw [coeff_eval_apply,map_sub,map_smul,G.atPoint_apply,G.atPoint_apply,
      hc a x.property,hc 0 x.property,P₁,P₁,coeff_zero x.property]
    simp
  · change coeff_eval x.val (mem_disk.mpr x.property.le) a
        (matOf n (D3 (rep M hr s) x (outward R x))) =
      (edge (V a s) x).1 - (edge (V 0 s) x).1
    rw [coeff_eval_apply,hb a x,hb 0 x]
    simp only [P,P₂,coeff_zero (mem_disk.mpr x.property.le)]
    simp
  · change (0:ℝ) = (edge (V a s) x).2 - (edge (V 0 s) x).2
    rw [hb a x,hb 0 x]
    exact (sub_self _).symm

/-- The difference between the shifted operator at a and at zero is bounded
and linear in a, with values in the space of bounded operators. -/
theorem linear_P (hr : RangeCondition R α)
    (V : Coeff n R α → M.Even →L[ℝ] Output G L)
    (hv : ∀ a, IsP (coeff a) (fun x => d • x) t (V a)) :
    ∃ B : Coeff n R α →L[ℝ] M.Even →L[ℝ] Output G L, ∀ a, B a = V a - V 0 := by
  let I := M.Even × Location n R
  let F (i : I) := variablePart (α:=α) t (rep M hr i.1) i.2
  let Q (i : I) := outputAt G L i.2 ∘L ContinuousLinearMap.apply ℝ (Output G L) i.1
  have he (a : Coeff n R α) (i : I) : F i a = Q i (V a - V 0) :=
    variablePart_eq hr V hv a i.1 i.2
  have hu (a : Coeff n R α) (B : M.Even →L[ℝ] Output G L) (hb : ∀ i, F i a = Q i B) :
      B = V a - V 0 := by
    apply ContinuousLinearMap.ext
    intro s
    exact outputAt_ext hr.pos fun i => (hb (s,i)).symm.trans (he a (s,i))
  obtain ⟨B,hB⟩ := relation_map F Q (fun a => ⟨_,he a,hu a⟩)
  exact ⟨B,fun a => hu a (B a) (hB a)⟩

theorem family_P (M : HolderModel n R α 4 ℝ) (G : HolderModel n R α 0 ℝ)
    (L : HolderModel n R α 1 ℝ) (hr : RangeCondition R α) (d t : ℝ) :
    ∃ V : Coeff n R α → M.Even →L[ℝ] Output G L, Continuous V ∧
      ∀ a, IsP (coeff a) (fun x => d • x) t (V a) := by
  choose V hv using fun a : Coeff n R α =>
    P_exists M G L hr (coeff_reg a) (fun x _ => coeff_even a x) d t
  obtain ⟨B,hB⟩ := linear_P hr V hv
  refine ⟨V,?_,hv⟩
  exact (B.continuous.add (continuous_const (y:=V 0))).congr
    fun a => (congrArg (· + V 0) (hB a)).trans (sub_add_cancel _ _)

end CapillaryLp.DiskSpace.LLN
