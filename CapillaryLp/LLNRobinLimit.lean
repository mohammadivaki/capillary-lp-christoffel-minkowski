import CapillaryLp.LLNRobinSchauder
import CapillaryLp.ClosedLimit

/-! # Passage to the limit in the Robin problem on the disk -/
noncomputable section
open Set Metric Filter Topology TauCeti
open scoped NNReal RealInnerProductSpace ContDiff Matrix.Norms.Elementwise

namespace CapillaryLp.DiskSpace.LLN.RobinProblem

variable {n : ℕ} {R : ℝ} {α : ℝ≥0} {u f : E n → ℝ} {x : E n}
    {U : ℕ → E n → ℝ} {B : ℝ≥0}

def derivatives (u : E n → ℝ) (x : E n) : Fields n := (u x,fderiv ℝ u x,D2 u x)

theorem derivatives_cont (hu : C2 R u) : ContinuousOn (derivatives u) (disk n R) :=
  fun x hx => ((hu x hx).continuousAt.prodMk
    ((hu.diffD hx).continuousAt.prodMk (cd2_D2_cont (hu x hx)))).continuousWithinAt

theorem limit_derivatives (hr : RangeCondition R α) (hc : ∀ i, C2 R (U i))
    (hU : UniformRegular R α 2 U)
    {F : E n → Fields n} (ht : TendstoUniformlyOn (fun i => derivatives (U i)) F atTop (disk n R)) :
    ∃ u, Regular R α 2 u ∧ C2 R u ∧ EqOn (derivatives u) F (disk n R) := by
  let a := fun x => (F x).1
  let b := fun x => (F x).2.1
  let c := fun x => (F x).2.2
  have ha (x : E n) (hx : x ∈ disk n R) : Tendsto (fun i => U i x) atTop (𝓝 (a x)) :=
    (continuous_fst.tendsto (F x)).comp (ht.tendsto_at hx)
  have hb : TendstoUniformlyOn (fun i => fderiv ℝ (U i)) b atTop (disk n R) := by
    refine Metric.tendstoUniformlyOn_iff.mpr fun ε hε => ?_
    filter_upwards [Metric.tendstoUniformlyOn_iff.mp ht ε hε] with i hi
    intro x hx
    have hh := hi x hx
    rw [Prod.dist_eq,Prod.dist_eq,max_lt_iff,max_lt_iff] at hh
    exact hh.2.1
  have hC : TendstoUniformlyOn (fun i => D2 (U i)) c atTop (disk n R) := by
    refine Metric.tendstoUniformlyOn_iff.mpr fun ε hε => ?_
    filter_upwards [Metric.tendstoUniformlyOn_iff.mp ht ε hε] with i hi
    intro x hx
    have hh := hi x hx
    rw [Prod.dist_eq,Prod.dist_eq,max_lt_iff,max_lt_iff] at hh
    exact hh.2.2
  have hA := uniform_closed_two hr.low hc hU.uniform (uniform_D hr hc hU).uniform
    (uniform_D2 hr hc hU).uniform ha
  obtain ⟨u,hu,he,hu'⟩ := hA.extension hr.pos hr.low
  have h2 : C2 R u := fun _ _ => (hu.of_le (by norm_num)).contDiffAt
  have h₁ (x : E n) (hx : x ∈ disk n R) : HasFDerivWithinAt a (b x) (disk n R) x :=
    (disk_convex n R).hasFDerivWithinAt_of_tendstoLocallyUniformlyOn
      hb.tendstoLocallyUniformlyOn (fun i _ hy => ((hc i).diff hy).hasFDerivAt.hasFDerivWithinAt) ha hx
  have h₂ (x : E n) (hx : x ∈ disk n R) : HasFDerivWithinAt b (c x) (disk n R) x :=
    (disk_convex n R).hasFDerivWithinAt_of_tendstoLocallyUniformlyOn
      hC.tendstoLocallyUniformlyOn (fun i _ hy => ((hc i).diffD hy).hasFDerivAt.hasFDerivWithinAt)
      (fun _ hy => hb.tendsto_at hy) hx
  have hf : EqOn (fderiv ℝ u) b (disk n R) := fun x hx =>
    (disk_unique n hr.pos x hx).eq (h2.diff hx).hasFDerivAt.hasFDerivWithinAt
      ((h₁ x hx).congr he (he hx))
  refine ⟨u,hu',h2,fun x hx => Prod.ext (he hx) (Prod.ext (hf hx) ?_)⟩
  exact (disk_unique n hr.pos x hx).eq (h2.diffD hx).hasFDerivAt.hasFDerivWithinAt
    ((h₂ x hx).congr hf (hf hx))

theorem compact_solution (hr : RangeCondition R α) (hc : ∀ i, C2 R (U i))
    (hU : UniformRegular R α 2 U) :
    ∃ u, Regular R α 2 u ∧ C2 R u ∧ ∃ w : ℕ → ℕ, StrictMono w ∧
      TendstoUniformlyOn (fun i => derivatives (U (w i))) (derivatives u) atTop (disk n R) := by
  have hall : Uniform α (fun i => derivatives (U i)) (disk n R) :=
    hU.uniform.prod ((uniform_D hr hc hU).uniform.prod (uniform_D2 hr hc hU).uniform)
  obtain ⟨F,w,hw,ht⟩ := hall.subseq hr.low
  have hwU := regular_two (fun i => hc (w i)) (hU.uniform.subsequence w)
    ((uniform_D hr hc hU).uniform.subsequence w) ((uniform_D2 hr hc hU).uniform.subsequence w)
  obtain ⟨u,hu,hc',he⟩ := limit_derivatives hr (fun i => hc (w i)) hwU ht
  refine ⟨u,hu,hc',w,hw,Metric.tendstoUniformlyOn_iff.mpr fun ε hε => ?_⟩
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp ht ε hε] with i hi
  intro x hx
  rw [he hx]
  exact hi x hx

theorem limit_S (hr : RangeCondition R α) (hc : ∀ i, C2 R (U i))
    (hb : ∀ i x, ‖x‖ = R → S₂ R (U i) x = 0)
    (hU : UniformRegular R α 2 U)
    (hf : ∀ x ∈ disk n R, Tendsto (fun i => S₁ (U i) x) atTop (𝓝 (f x))) :
    ∃ u, Regular R α 2 u ∧ C2 R u ∧ EqOn (S₁ u) f (disk n R) ∧
      (∀ x, ‖x‖ = R → S₂ R u x = 0) ∧ ∃ w : ℕ → ℕ, StrictMono w ∧
      TendstoUniformlyOn (fun i => derivatives (U (w i))) (derivatives u) atTop (disk n R) := by
  obtain ⟨u,hu,hu',w,hw,ht⟩ := compact_solution hr hc hU
  refine ⟨u,hu,hu',?_,?_,w,hw,ht⟩
  · intro x hx
    have h : Continuous (fun p : Fields n => traceForm n p.2.2) :=
      (traceForm n).continuous.comp continuous_snd.snd
    have h₁ := (h.tendsto (derivatives u x)).comp (ht.tendsto_at hx)
    change Tendsto (fun i => S₁ (U (w i)) x) atTop (𝓝 (S₁ u x)) at h₁
    have h₂ := (hf x hx).comp hw.tendsto_atTop
    exact tendsto_nhds_unique h₁ h₂
  · intro x hx
    have h : Continuous (fun p : Fields n => p.2.1 (outward R x) + p.1) :=
      (continuous_snd.fst.clm_apply continuous_const).add continuous_fst
    have he := (h.tendsto (derivatives u x)).comp (ht.tendsto_at (mem_disk.mpr hx.le))
    change Tendsto (fun i => S₂ R (U (w i)) x) atTop (𝓝 (S₂ R u x)) at he
    simp_rw [fun i => hb (w i) x hx] at he
    exact tendsto_nhds_unique he tendsto_const_nhds

end CapillaryLp.DiskSpace.LLN.RobinProblem
