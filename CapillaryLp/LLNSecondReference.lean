import CapillaryLp.LLNSecondMaximum
import CapillaryLp.FourthIso
import CapillaryLp.JetIdentities

/-! # The reference oblique isomorphism -/

noncomputable section

open Set Metric Filter Topology
open scoped NNReal RealInnerProductSpace ContDiff Matrix.Norms.Elementwise

namespace CapillaryLp.DiskSpace.LLN

variable {n : ℕ} {R N : ℝ} {u v y h : E n → ℝ} {x a : E n}
    {A : E n → DualMat n} {β : E n → E n}

open HolderModel

variable {α : ℝ≥0} {M : HolderModel n R α 4 ℝ} {D : HolderModel n R α 2 ℝ}
    {H : HolderModel n R α 3 ℝ} {l L d c : ℝ}

theorem IsSecond.reference_equations {B : M.Even →L[ℝ] Input D H}
    (hB : IsSecond A d (-d) B) (hr : RangeCondition R α)
    (s : M.Even) (hu : C2 R u) (hs : EqOn (M.function s) u (disk n R)) :
    EqOn (D.function (B s).1) (linearOp A u) (disk n R) ∧
    ∀ x : Rim n R, H.boundaryAt x (B s).2 = boundaryOp (fun _ => d) u x := by
  have he := (rep_eq hr s).symm.trans hs
  constructor
  · intro x hx
    exact (hB.first s _ (rep4 hr s) (rep_eq hr s) hx).trans (congrArg (A x)
      (disk_Hess_eq hr.pos (rep4 hr s).c3.c2 hu he hx))
  intro x
  have hx := mem_disk.mpr x.2.le
  rw [hB.second s _ (rep4 hr s) (rep_eq hr s) x,boundaryOp,
    disk_deriv_eq hr.pos hx ((rep4 hr s).c3.c2.diff hx) (hu.diff hx) he,he hx,
    map_smul,smul_eq_mul]
  ring

theorem IsSecond.reference_iso {B : M.Even →L[ℝ] Input D H}
    (hB : IsSecond A d (-d) B) (hr : RangeCondition R α)
    (hi : InverseData R α 2 A (fun _ => d)) : B.IsInvertible := by
  apply ContinuousLinearMap.isInvertible_iff_bijective.mpr
  constructor
  · intro s v he
    obtain ⟨hs,gs⟩ := hB.reference_equations hr s (rep4 hr s).c3.c2 (rep_eq hr s)
    obtain ⟨hv,gv⟩ := hB.reference_equations hr v (rep4 hr v).c3.c2 (rep_eq hr v)
    rw [he] at hs gs
    apply M.ext_even hr.pos
    refine (rep_eq hr s).trans (EqOn.trans ?_ (rep_eq hr v).symm)
    exact hi.unique _ _ (rep4 hr s).c3.c2 (rep4 hr v).c3.c2 (rep_even hr s) (rep_even hr v)
      (hs.symm.trans hv) (fun x hx => (gs ⟨x,hx⟩).symm.trans (gv _))
  rintro ⟨f,g⟩
  obtain ⟨y,hy,he,hb⟩ := H.boundary_rep g
  obtain ⟨u,hu,hreg,hev,hf,hg⟩ := hi.exists_sol (D.function f) y (D.function_reg f)
    (D.parity f) hy he
  obtain ⟨s,hs⟩ := M.of_even hr.low hreg hev
  obtain ⟨hs₁,hs₂⟩ := hB.reference_equations hr s hu hs
  exact ⟨s,Prod.ext (D.ext_even hr.pos (hs₁.trans hf))
    (H.boundary_ext fun x => (hs₂ x).trans ((hg _ x.2).trans (hb x).symm))⟩

set_option maxHeartbeats 600000 in
theorem second_reference (M : HolderModel n R α 4 ℝ) (N : HolderModel n R α 2 ℝ)
    (H : HolderModel n R α 3 ℝ) (hn : 2 ≤ n) (hr : RangeCondition R α) (hd : 0 < d) :
    ∃ (A : E n → DualMat n) (B : M.Even →L[ℝ] Input N H), Regular R α 2 A ∧
      ContDiff ℝ 2 A ∧ (∀ x ∈ disk n R, A (-x) = A x) ∧
      (∃ l L, 0 < l ∧ l ≤ L ∧ ∀ x ∈ disk n R, EllipticBounds l L (A x)) ∧
      IsSecond A d (-d) B ∧ B.IsInvertible := by
  let v := model (n:=n) R
  have hv : ContDiff ℝ ∞ v := model_smooth R
  have hb : Background R 1 v := ⟨le_rfl,by omega,fun _ _ => hv.contDiffAt,model_cap n R,
    model_positive n hr.pos,model_even n R⟩
  let A := sigmaOperator 1 v
  have ha : ContDiff ℝ ∞ A := Frozen.sigmaOperator_smooth hv 1
  have hD := sigmaOperator_data hr.pos hb.smooth hb.even 1
  have hc : OperatorData R A (fun _ => d) :=
    ⟨hD.smooth,hD.even,fun _ _ => contDiffAt_const,fun _ _ => hd,fun _ _ => rfl⟩
  have hinv := (hb.hom_fourth hr).full hr hc
  have he := sigmaOperator_principal hr hb.smooth hb.even hb.cap hb.low hb.high
  obtain ⟨l,L,hl,hl',hell⟩ := compact_elliptic ((disk_compact n R).image ha.continuous) (by
    rintro _ ⟨x,hx,rfl⟩ a ha
    exact he.pos x hx a ha)
  have hre : Regular R α 2 A := regular_smooth hr.high.le hD.smooth _
  obtain ⟨B,hB⟩ := second_exists M N H hr hre hD.even d (-d)
  exact ⟨A,B,hre,ha.of_le (by simp),hD.even,
    ⟨l,L,hl,hl',fun _ hx => hell _ (mem_image_of_mem A hx)⟩,hB,hB.reference_iso hr hinv⟩

end CapillaryLp.DiskSpace.LLN
