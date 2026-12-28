import CapillaryLp.LLNRobin
import CapillaryLp.LLNPrincipal

/-! # Reflection of the elliptic coefficients in the radial direction -/
noncomputable section
open Set Metric Filter Topology TauCeti
open scoped NNReal RealInnerProductSpace ContDiff Matrix.Norms.Elementwise

namespace CapillaryLp.DiskSpace.LLN.Oblique

variable {ι : Type} {n : ℕ} {R l L : ℝ} {α : ℝ≥0} {x : E n}
    {A : ι → E n → DualMat n} {U : ι → E n → ℝ}

def Q (R : ℝ) (x : E n) : E n →L[ℝ] E n :=
  ContinuousLinearMap.id ℝ _ - ((2 / R^2) • innerSL ℝ x).smulRight x

theorem Q_apply (R : ℝ) (x a : E n) : Q R x a = a - (2/R^2 * ⟪x,a⟫) • x := rfl

theorem Q_rim (hx : ‖x‖ = R) : Q R x = mirror x := by rw [mirror,hx,Q]

theorem Q_smooth (n : ℕ) (R : ℝ) : ContDiff ℝ ∞ (Q (n:=n) R) :=
  contDiff_const.sub (((innerSL ℝ).contDiff.const_smul _).smulRight contDiff_id)

theorem Q_self (R : ℝ) (x a b : E n) : ⟪a,Q R x b⟫ = ⟪Q R x a,b⟫ := by
  rw [Q_apply,Q_apply,inner_sub_left,inner_sub_right,real_inner_smul_left,
    real_inner_smul_right,real_inner_comm a x]
  ring

theorem Q_outer (R : ℝ) (x b : E n) :
    conjugate (Q R x) (CapillaryLp.outer b b) = CapillaryLp.outer (Q R x b) (Q R x b) :=
  form_ext fun _ _ => by rw [form_conjugate,outer_form,outer_form,Q_self,Q_self]

def symmetric (R : ℝ) (A : ι → E n → DualMat n) (i : ι) (x : E n) : DualMat n :=
  A i x + A i x ∘L conjugate (Q R x)

theorem symmetric_holder (hr : RangeCondition R α) (hA : Uniform α A (disk n R)) :
    Uniform α (symmetric R A) (disk n R) := by
  have hc : Holds α (fun x : E n => conjugate (Q R x)) (disk n R) :=
    holds_c1 hr.high.le (disk_compact n R) fun _ _ =>
      ((conjugate_cd n).comp ((Q_smooth n R).of_le (by simp))).contDiffAt
  have hh := hA.compL (hc.uniform (ι:=ι) hr.low (disk_compact _ _))
  exact @Uniform.plus ι n R α (DualMat n) _ _ _ _
    (inferInstanceAs (FiniteDimensional ℝ (DualMat n))) hA hh

theorem symmetric_common (hr : RangeCondition R α) (hl : 0 < l)
    (hA : Uniform α A (disk n R))
    (hell : ∀ i x, x ∈ disk n R → EllipticBounds l L (A i x)) :
    Common R α (symmetric R A) := by
  have hs := symmetric_holder hr hA
  refine ⟨hs,?_,?_⟩
  · obtain ⟨_,M,hm⟩ := hs
    let K := {F : DualMat n | ∀ b, l * ‖b‖^2 ≤ F (CapillaryLp.outer b b)}
    have hc : IsClosed K := by
      rw [show K = ⋂ b, {F : DualMat n | l * ‖b‖^2 ≤ F (CapillaryLp.outer b b)} by
        ext; simp [K]]
      exact isClosed_iInter fun b => isClosed_le continuous_const
        (continuous_id.clm_apply continuous_const)
    let _ : ProperSpace (DualMat n) := @FiniteDimensional.proper ℝ _ _ _ _ _
      (inferInstanceAs (FiniteDimensional ℝ (DualMat n)))
    refine ⟨closedBall 0 (M:ℝ) ∩ K,(isCompact_closedBall _ _).inter_right hc,?_,?_⟩
    · intro i x hx
      refine ⟨mem_closedBall_zero_iff.mpr ((hm i).2 _ hx),fun b => ?_⟩
      have hb (a : E n) := (hell i x hx).1 a
      simp only [principal_form] at hb
      change _ ≤ A i x (CapillaryLp.outer b b) +
        A i x (conjugate (Q R x) (CapillaryLp.outer b b))
      rw [Q_outer]
      exact (hb b).trans (le_add_of_nonneg_right
        ((mul_nonneg hl.le (sq_nonneg _)).trans (hb (Q R x b))))
    · intro F hF b hb
      exact (mul_pos hl (sq_pos_of_pos (norm_pos_iff.mpr hb))).trans_le (hF.2 b)
  · intro i x hx P
    have hn : x ≠ 0 := norm_ne_zero_iff.mp (hx.trans_ne hr.pos.ne')
    change A i x (conjugate (mirror x) P) +
      A i x (conjugate (Q R x) (conjugate (mirror x) P)) =
        A i x P + A i x (conjugate (Q R x) P)
    rw [Q_rim hx,mirror_twice hn,add_comm]

theorem symmetric_trace (hr : RangeCondition R α) (hA : Uniform α A (disk n R))
    (hc : ∀ i, C2 R (U i))
    (hF : Uniform α (principalTrace A U) (disk n R))
    (hD : Uniform α (fun i x => D2 (U i) x x) (disk n R)) :
    Uniform α (principalTrace (symmetric R A) U) (disk n R) := by
  let c (a x : E n) := 2/R^2 * ⟪x,a⟫
  let D (p : E n × Form n) : Mat n := Matrix.of fun i j =>
    -(c (e j) p.1 * p.2 (e i)) - c (e i) p.1 * p.2 (e j) +
      c (e i) p.1 * (c (e j) p.1 * p.2 p.1)
  have hd : ContDiff ℝ ∞ D := by
    refine Frozen.matrix_smooth fun i j => ?_
    simp only [D,Matrix.of_apply,c]
    have h (a : E n) : ContDiff ℝ ∞ (fun z : E n × Form n => ⟪z.1,a⟫) :=
      contDiff_fst.inner ℝ contDiff_const
    have hi := h (e i)
    have hj := h (e j)
    fun_prop
  have hx : Uniform α (fun _ : ι => (id : E n → E n)) (disk n R) :=
    (UniformRegular.fixed (regular_smooth hr.high.le (fun _ _ => contDiffAt_id) 0) hr.low).uniform
  have hh := (hx.prod hD).map hd
  refine ((hF.add hF).add (Uniform.ap (X:=Mat n) (Y:=ℝ) hA hh)).congr ?_
  intro i x hx
  have he : conjugate (Q R x) (Hess (U i) x) =
      Hess (U i) x + D (x,D2 (U i) x x) := by
    ext a b
    rw [conjugate_apply,mat_congr_entry,form_Hess (hc i _ hx),Matrix.add_apply,Hess_apply]
    simp [Q_apply,D,c]
    rw [(hc i).symm hx (e b) (e a),(hc i).symm hx (e b) x]
    ring
  change _ + _ + _ = A i x (Hess (U i) x) + A i x (conjugate (Q R x) (Hess (U i) x))
  rw [he,map_add,← add_assoc]
  rfl

end CapillaryLp.DiskSpace.LLN.Oblique
