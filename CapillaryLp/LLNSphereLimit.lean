import CapillaryLp.LLNSphereEstimate

/-! # The polynomial limit satisfies the equation away from the origin -/

noncomputable section

open Set Metric Filter Topology
open scoped NNReal RealInnerProductSpace ContDiff Matrix.Norms.Elementwise

namespace CapillaryLp.DiskSpace.LLN

variable {n : ℕ} {R N : ℝ} {u v y h : E n → ℝ} {x a : E n}
    {A : E n → DualMat n} {β : E n → E n}

variable {α : ℝ≥0} {f : E n → ℝ} {M : ℝ≥0} {r : ℝ}

def shift {X : Type} (x : E n) (f : E n → X) (z : E n) := f (z+x)

theorem shift_cd {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {f : E n → X} {k : WithTop ℕ∞} {z : E n}
    (hf : ContDiffAt ℝ k f (z+x)) : ContDiffAt ℝ k (shift x f) z :=
  hf.comp z (contDiffAt_id.add contDiffAt_const)

theorem shift_D {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {f : E n → X} {z : E n} (hf : DifferentiableAt ℝ f (z+x)) :
    fderiv ℝ (shift x f) z = fderiv ℝ f (z+x) :=
  (hf.hasFDerivAt.comp z ((hasFDerivAt_id z).add_const x)).fderiv

theorem shift_D2 {z : E n} (hf : ContDiffAt ℝ 2 f (z+x)) :
    D2 (shift x f) z = D2 f (z+x) := by
  have he : fderiv ℝ (shift x f) =ᶠ[𝓝 z] shift x (fderiv ℝ f) :=
    ((show ContinuousAt (fun y => y+x) z from continuousAt_id.add continuousAt_const).eventually
      (hf.eventually (by simp))).mono fun _ hy => shift_D (cd2_diff hy)
  exact he.fderiv_eq.trans (shift_D (cd2_diffD hf))

theorem shift_lap {z : E n} (hf : ContDiffAt ℝ 2 f (z+x)) :
    lap (shift x f) z = lap f (z+x) := by
  simp only [lap,shift_D2 hf]

set_option maxHeartbeats 800000 in
theorem unshift_cd {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {f : E n → X} {k : WithTop ℕ∞} {z : E n}
    (hf : ContDiffAt ℝ k (shift x f) z) : ContDiffAt ℝ k f (z+x) := by
  have hg : ContDiffAt ℝ k (shift x f) (z+x-x) := by rw [add_sub_cancel_right]; exact hf
  have ht : ContDiffAt ℝ k (fun y : E n => y-x) (z+x) := contDiffAt_id.sub contDiffAt_const
  have h := hg.comp (z+x) ht
  have he : shift x f ∘ (fun y => y - x) = f := by funext y; simp [shift]
  rwa [he] at h

theorem regular_at_zero {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {f : E n → X} {k : ℕ} (hr : RangeCondition r α) (hf : Regular r α k f) :
    ContDiffAt ℝ k f 0 :=
  (hf.cd hr.pos hr.low).contDiffAt (closedBall_mem_nhds _ hr.pos)

theorem shift_regular_cd {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {f : E n → X} {k : ℕ} (hr : RangeCondition r α) (hf : Regular r α k (shift x f)) :
    ContDiffAt ℝ k f x := by
  simpa using unshift_cd (regular_at_zero hr hf)

def radialCoeff (R : ℝ) (x : E n) := (R/‖x‖)^2

theorem radialCoeff_smooth (R : ℝ) (hx : x ≠ 0) : ContDiffAt ℝ ∞ (radialCoeff R) x := by
  have hn : ContDiffAt ℝ ∞ (fun z : E n => ‖z‖) x := contDiffAt_id.norm ℝ hx
  exact (contDiffAt_const.div hn (norm_ne_zero_iff.mpr hx)).pow 2

theorem radial_local_solve (hn : 2 ≤ n) (hr : RangeCondition R α)
    (hf : Holds α f (disk n R)) :
    ∃ v : E n → ℝ, (∀ x, x ≠ 0 → ∃ r, RangeCondition r α ∧ Regular r α 2 (shift x v)) ∧
      (∀ x, x ≠ 0 → lap v x = radialCoeff R x * (onRays R f x + v x)) ∧
      v = onRays R v := by
  obtain ⟨U,u,M,hu,hb,hF,ht,hg⟩ := T_approx_solve hn hr hf
  let v := onRays R u
  have hl (x : E n) (hx : x ≠ 0) :
      (∃ r, RangeCondition r α ∧ Regular r α 2 (shift x v)) ∧
      lap v x = radialCoeff R x * (onRays R f x + v x) := by
    let r := ‖x‖/4
    have hp : 0 < r := by unfold r; exact div_pos (norm_pos_iff.mpr hx) (by norm_num)
    have h₀ : RangeCondition r α := ⟨hp,hr.low,hr.high⟩
    have h₁ : RangeCondition (r/2) α := ⟨half_pos hp,hr.low,hr.high⟩
    have hne (z : E n) (hz : z ∈ disk n (2*r)) : z+x ≠ 0 := by
      intro he
      have hh := mem_disk.mp hz
      rw [eq_neg_of_add_eq_zero_left he,norm_neg] at hh
      unfold r at hh
      linarith [norm_pos_iff.mpr hx]
    let V (j : ℕ) := shift x (onRays R (U j))
    let c := shift x (radialCoeff R)
    let F (j : ℕ) (z : E n) := c z * onRays R (T R (U j)) (z+x)
    have hU (j : ℕ) : C2 R (U j) := fun _ _ => (hu j).contDiffAt.of_le (by simp)
    have hc : Holds α c (disk n (2*r)) :=
      holds_c1 hr.high.le (disk_compact _ _)
        (fun z hz => (shift_cd (radialCoeff_smooth R (hne _ hz))).of_le (by simp))
    have hc' : Holds α (-c) (disk n (2*r)) :=
      holds_c1 hr.high.le (disk_compact _ _)
        (fun z hz => ((shift_cd (radialCoeff_smooth R (hne _ hz))).of_le (by simp)).neg)
    have hv (j : ℕ) : C2 (2*r) (V j) := fun z hz =>
      shift_cd (onRays_c2 hr.pos (hU j) (hne _ hz))
    have hM (j : ℕ) (z : E n) (hz : z ∈ disk n (2*r)) : |V j z| ≤ M :=
      hb j _ (project_norm hr.pos (hne _ hz))
    have hG : Uniform α F (disk n (2*r)) := by
      obtain ⟨K,hK⟩ := compact_lipschitz (f:=shift x (project R)) (disk_compact n (2*r))
        (fun z hz => (shift_cd (project_smooth R (hne _ hz))).of_le (by simp))
      exact (hc.uniform hr.low (disk_compact _ _)).mul
        (hF.pre hK (fun _ hz => mem_disk.mpr (project_norm hr.pos (hne _ hz)).le))
    have he (j : ℕ) (z : E n) (hz : z ∈ disk n (2*r)) :
        lap (V j) z + (-c) z * V j z = F j z := by
      unfold V F
      rw [shift_lap (onRays_c2 hr.pos (hU j) (hne _ hz)),onRays_lap hr.pos (hU j) (hne _ hz)]
      simp only [c,shift,radialCoeff,Pi.neg_apply]
      ring
    have ht' (z : E n) (hz : z ∈ disk n (r/2)) :
        Tendsto (fun j => V j z) atTop (𝓝 (shift x v z)) :=
      ht _ (project_norm hr.pos (hne _ (closedBall_subset_closedBall (by linarith : r/2 ≤ 2*r) hz)))
    have hg' : Tendsto (fun j => F j 0) atTop (𝓝 (radialCoeff R x * onRays R f x)) := by
      have hh := (hg _ (mem_disk.mpr (project_norm hr.pos hx).le)).const_mul (radialCoeff R x)
      simpa only [F,c,shift,onRays,Function.comp_apply,zero_add] using hh
    obtain ⟨hreg,hpde⟩ := sphere_closed (by omega) h₀ hv hM hc' hG he ht' hg'
    have hvx : ContDiffAt ℝ 2 v x := by simpa using shift_regular_cd h₁ hreg
    rw [shift_lap (show ContDiffAt ℝ 2 v (0+x) by simpa),zero_add] at hpde
    simp only [c,Pi.neg_apply,shift,zero_add] at hpde
    exact ⟨⟨_,h₁,hreg⟩,by linarith only [hpde]⟩
  refine ⟨v,fun _ hx => (hl _ hx).1,fun _ hx => (hl _ hx).2,?_⟩
  funext x
  by_cases hx : x = 0
  · simp [hx,v,onRays,project]
  exact (onRays_scale R u x (div_pos hr.pos (norm_pos_iff.mpr hx))).symm

end CapillaryLp.DiskSpace.LLN
