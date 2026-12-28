import CapillaryLp.LLNRobinBound
import CapillaryLp.BoundaryLift

/-! # Solvability of the auxiliary Robin problem S of Li, Liu and Nguyen -/
noncomputable section
open Set Metric Filter Topology TauCeti
open scoped NNReal RealInnerProductSpace ContDiff Matrix.Norms.Elementwise

namespace CapillaryLp.DiskSpace.LLN

variable {n : ℕ} {R : ℝ} {α : ℝ≥0} {f g : E n → ℝ}

namespace RobinProblem

theorem homogeneous (hn : 0 < n) (hr : RangeCondition R α)
    (hf : Regular R α 0 f) :
    ∃ u, Regular R α 2 u ∧ C2 R u ∧ EqOn (S₁ u) f (disk n R) ∧
      ∀ z, ‖z‖ = R → S₂ R u z = 0 := by
  obtain ⟨p,hp,hB,ht⟩ := approximation hr hf
  choose U hU hL hb using fun i => polynomial_solution hn hr.pos (hp i)
  have hc : ∀ i, C2 R (U i) := fun i x _ => poly_c2 (hU i) x
  have hl : Uniform α (fun i => S₁ (U i)) (disk n R) := hB.congr fun i x _ => congrFun (hL i).symm x
  obtain ⟨B,hBound⟩ := bounded_derivatives hn hr hc hb hl
  have hreg := uniform_two hn hr hc hb hBound hl
  obtain ⟨u,hu,hu',he,hrim,_⟩ := limit_S (f:=f) hr hc hb hreg
    (fun x hx => (ht x hx).congr fun i => (congrFun (hL i) x).symm)
  exact ⟨u,hu,hu',he,hrim⟩

theorem prescribed_normal (hr : RangeCondition R α) (hg : Regular R α 1 g) :
    ∃ v, Regular R α 2 v ∧ C2 R v ∧ ∀ z, ‖z‖ = R → S₂ R v z = g z := by
  obtain ⟨η,hη⟩ := cutoff_exists n hr.pos
  have hs : Regular R α 1 (fun z => R * g z) :=
    (regular_smooth hr.high.le (f:=fun _ => R) (fun _ _ => contDiffAt_const) 1).mul hg hr.low
  obtain ⟨b,hb,he,hb'⟩ := hs.extension hr.pos hr.low
  have hc : ContDiff ℝ 1 b := hb.of_le (by norm_num)
  have ht := hη.regular (m:=0) hr hb' hb
  obtain ⟨v,hv,hv',hv''⟩ := ht.extension hr.pos hr.low
  have h₂ : C2 R v := fun _ _ => (hv.of_le (by norm_num)).contDiffAt
  have hd : Differentiable ℝ (normalLift R η b) := fun x =>
    ((depth_cd n R).differentiable (by simp) x).mul (hη.mean_diff hc x)
  refine ⟨v,hv'',h₂,fun z hz => ?_⟩
  have hm := mem_disk.mpr hz.le
  have h₀ : normalLift R η b z = 0 := by rw [normalLift,depth_zero hr.pos hz,zero_mul]
  have h₁ := hη.lift_robin hr.pos hc hz
  rw [h₀,sub_zero,he hm] at h₁
  rw [S₂,disk_deriv_eq hr.pos hm (h₂.diff hm) (hd z) hv',hv' hm,h₀,add_zero,outward,
    map_smul,smul_eq_mul,h₁,inv_mul_cancel_left₀ hr.pos.ne']

end RobinProblem

/-- On the closed ball the Robin Laplacian maps the Hölder space of
order two onto interior data of order zero and boundary data of order one. -/
theorem S_solve (hn : 2 ≤ n) (hr : RangeCondition R α)
    (hf : Regular R α 0 f) (hg : Regular R α 1 g) :
    ∃ u, Regular R α 2 u ∧ C2 R u ∧ EqOn (S₁ u) f (disk n R) ∧
      ∀ z, ‖z‖ = R → S₂ R u z = g z := by
  obtain ⟨v,hv,hc,hb⟩ := RobinProblem.prescribed_normal hr hg
  have hl : Regular R α 0 (S₁ v) := (hv.hess hr.pos hc).linear (traceForm n)
  obtain ⟨w,hw,hd,hi,he⟩ := RobinProblem.homogeneous (by omega : 0 < n) hr (hf.sub hl)
  refine ⟨v+w,hv.add hw,fun z hz => (hc z hz).add (hd z hz),?_,?_⟩
  · intro z hz
    have h : S₁ (v+w) z = S₁ v z + S₁ w z := by
      simpa only [S₁,one_smul,one_mul] using lap_linear_comb (hc _ hz) (hd _ hz) 1
    rw [h,hi hz]
    exact add_sub_cancel _ _
  · intro z hz
    have hm := mem_disk.mpr hz.le
    have h : S₂ R (v+w) z = S₂ R v z + S₂ R w z := by
      simp [S₂,fderiv_add (hc.diff hm) (hd.diff hm)]
      ring
    rw [h,hb z hz,he z hz,add_zero]

end CapillaryLp.DiskSpace.LLN
