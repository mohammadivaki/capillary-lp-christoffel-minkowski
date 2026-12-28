import CapillaryLp.OperatorData

/-! # Evaluation of the equation and the boundary condition as linear maps -/
noncomputable section

open Set Metric Filter Topology TauCeti
open scoped NNReal RealInnerProductSpace ContDiff

namespace CapillaryLp.DiskSpace

variable {ι : Type} {n : ℕ} {R : ℝ} {α : ℝ≥0} {x y : E n}
    {X Y Z : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {f f' : E n → X} {g : E n → Y} {D : E n → E n →L[ℝ] X} {m j : ℕ}
    {u v : E n → ℝ} {a b : E n}

open Matrix HolderModel
open scoped Matrix.Norms.Elementwise

variable {A : E n → DualMat n} {B : E n → ℝ} {k : ℕ}

variable (M : HolderModel n R α (m+2) ℝ) (N : HolderModel n R α m ℝ)
    (J : HolderModel n R α (m+1) ℝ)


abbrev Locations (n : ℕ) (R : ℝ) := disk n R ⊕ Rim n R

def observed (A : E n → DualMat n) (B : E n → ℝ) :
    Locations n R → M.Even →L[ℝ] ℝ
  | .inl x => A x ∘L matOf n ∘L M.secondAt x
  | .inr x => B x • (ContinuousLinearMap.apply ℝ ℝ x.val ∘L
      M.gradAt ⟨x,mem_disk.mpr x.2.le⟩ - M.atRim x)

def reported : Locations n R → N.Even × J.Boundary →L[ℝ] ℝ
  | .inl x => N.atPoint x ∘L ContinuousLinearMap.fst ℝ _ _
  | .inr x => J.boundaryAt x ∘L ContinuousLinearMap.snd ℝ _ _

def agreesWith (A : E n → DualMat n) (B : E n → ℝ) (v : M.Even)
    (z : N.Even × J.Boundary) := ∀ p, observed M A B p v = reported N J p z

theorem agreesWith_iff (hR : 0 < R) {v : M.Even}
    (hu : C2 R u) (he : EqOn (M.function v) u (disk n R)) (z : N.Even × J.Boundary) :
    agreesWith M N J A B v z ↔ EqOn (linearOp A u) (N.function z.1) (disk n R) ∧
      ∀ x : Rim n R, boundaryOp B u x = J.boundaryAt x z.2 := by
  have hl (x : disk n R) : observed M A B (.inl x) v = linearOp A u x := by
    change A x (matOf n (M.secondAt x v)) = _
    rw [M.secondAt_apply,M.second_eq hR (by omega) he hu x.2,matOf_Hess]
    rfl
  have hr (x : Rim n R) : observed M A B (.inr x) v = boundaryOp B u x := by
    have hx := mem_disk.mpr x.property.le
    change B x * (M.gradAt ⟨x,hx⟩ v x - M.atRim x v) = _
    rw [M.gradAt_apply,M.atRim_apply,M.grad_eq hR (by omega) he hu hx,he hx]
    rfl
  have hp (x : disk n R) : reported N J (.inl x) z = N.function z.1 x := N.atPoint_apply x _
  constructor
  · intro hm
    exact ⟨fun x hx => (hl ⟨x,hx⟩).symm.trans ((hm _).trans (hp _)),
      fun x => (hr x).symm.trans (hm (.inr x))⟩
  rintro ⟨hf,hg⟩ (x|x)
  · exact (hl x).trans ((hf x.2).trans (hp _).symm)
  exact (hr x).trans (hg x)

theorem OperatorData.forward_iso (h : OperatorData R A B) (hr : RangeCondition R α)
    (v : M.Even) : ∃! z, agreesWith M N J A B v z := by
  obtain ⟨u,hc,hu,he,hv⟩ := M.representative hr (by omega) v
  obtain ⟨F,hF⟩ := N.of_even hr.low (h.linear_reg hr hc hu) (h.linear_even hr.pos hc he)
  obtain ⟨G,hG⟩ := J.of_even hr.low (h.boundary_reg hr hc hu) (h.boundary_even hr.pos hc he)
  have heq (x : Rim n R) : J.boundaryAt x (J.trace G) = boundaryOp B u x :=
    (J.atRim_apply x G).trans (hG (mem_disk.mpr x.2.le))
  refine ⟨(F,J.trace G),(agreesWith_iff M N J hr.pos hc hv _).mpr
    ⟨hF.symm,fun x => (heq x).symm⟩,fun z hz => ?_⟩
  obtain ⟨hl,ht⟩ := (agreesWith_iff M N J hr.pos hc hv _).mp hz
  exact Prod.ext (N.ext_even hr.pos (hl.symm.trans hF.symm))
    (J.boundary_ext fun x => (ht x).symm.trans (heq x).symm)


end CapillaryLp.DiskSpace

