import CapillaryLp.OperatorGraph

/-! # The isomorphism criterion for the oblique derivative problem -/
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


theorem InverseData.reverse_iso (h : InverseData R α m A B) (hr : RangeCondition R α)
    (z : N.Even × J.Boundary) : ∃! v, agreesWith M N J A B v z := by
  obtain ⟨g,hg,hge,hb⟩ := J.boundary_rep z.2
  obtain ⟨u,hc,hu,he,hf,ht⟩ := h.exists_sol _ _ (N.function_reg z.1) (N.parity z.1) hg hge
  obtain ⟨v,hv⟩ := M.of_even hr.low hu he
  refine ⟨v,(agreesWith_iff M N J hr.pos hc hv _).mpr ⟨hf,
    fun x => (ht _ x.2).trans (hb x).symm⟩,fun w hw => ?_⟩
  obtain ⟨s,hs,_,hse,hw'⟩ := M.representative hr (by omega) w
  obtain ⟨hl,hd⟩ := (agreesWith_iff M N J hr.pos hs hw' _).mp hw
  have heq := h.unique s u hs hc hse he (hl.trans hf.symm) fun x hx =>
    (hd ⟨x,hx⟩).trans ((hb ⟨x,hx⟩).trans (ht x hx).symm)
  exact M.ext_even hr.pos (hw'.trans (heq.trans hv.symm))

theorem InverseData.iso (h : InverseData R α m A B) (hr : RangeCondition R α) :
    ∃ L : M.Even ≃L[ℝ] N.Even × J.Boundary, ∀ v, agreesWith M N J A B v (L v) :=
  relation_iso (observed M A B) (reported N J) (h.forward_iso M N J hr) (h.reverse_iso M N J hr)

theorem InverseData.spherical (h : InverseData R α m A B) (hr : RangeCondition R α) :
    ∃ L : M.Even ≃L[ℝ] N.Even × J.Boundary, ∀ v, ∀ u, C2 R u → EqOn (M.function v) u (disk n R) →
      EqOn (linearOp A (CapillaryLp.lift u)) (N.function (L v).1) (disk n R) ∧
        ∀ x : Rim n R, boundaryOp B (CapillaryLp.lift u) x = J.boundaryAt x (L v).2 := by
  obtain ⟨W,hW⟩ := M.multiply hr (u:=w) (fun _ _ => w_smooth.contDiffAt)
    (fun x _ => w_pos x) (fun x _ => w_neg x)
  obtain ⟨T,hT⟩ := h.iso M N J hr
  refine ⟨W.trans T,fun v u hu he => ?_⟩
  have hw : C2 R (CapillaryLp.lift u) := fun x hx => (w_cd2 x).mul (hu x hx)
  have he' : EqOn (M.function (W v)) (CapillaryLp.lift u) (disk n R) :=
    fun x hx => (hW v hx).trans (congrArg (w x * ·) (he hx))
  exact (agreesWith_iff M N J hr.pos hw he' _).mp (hT _)


end CapillaryLp.DiskSpace

