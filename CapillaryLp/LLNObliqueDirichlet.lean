import CapillaryLp.LLNObliqueReflection
import PaperLib.Analysis.EllipticPDE.BoundarySchauder

/-! # The Dirichlet estimate on the disk -/
noncomputable section
open Set Metric Filter Topology TauCeti
open scoped NNReal RealInnerProductSpace ContDiff Matrix.Norms.Elementwise

namespace CapillaryLp.DiskSpace.LLN.Oblique

variable {ι : Type} {n : ℕ} {R l L : ℝ} {α : ℝ≥0} {x : E n}
    {A : ι → E n → DualMat n} {U : ι → E n → ℝ}

theorem extend_holder {Y : Type} [MetricSpace Y] {f : E n → Y} {K : ℝ≥0} (hr : 0 < R)
    (hf : ContinuousOn f (disk n R)) (h : HolderOnWith K α f (ball 0 R)) :
    HolderOnWith K α f (disk n R) := by
  have he : closure (ball (0 : E n) R) = disk n R := closure_ball _ hr.ne'
  rw [← he] at hf ⊢
  refine HolderOnWith.of_dist_le fun x hx y hy => ?_
  refine le_on_closure (f:=fun a => dist (f a) (f y))
    (g:=fun a => K * dist a y ^ (α:ℝ)) ?_ (continuous_dist.comp_continuousOn (hf.prodMk continuousOn_const))
      (by fun_prop) hx
  intro a ha
  exact le_on_closure (f:=fun b => dist (f a) (f b)) (g:=fun b => K * dist a b ^ (α:ℝ))
    (fun _ hb => h.dist_le ha hb) (continuous_dist.comp_continuousOn (continuousOn_const.prodMk hf)) (by fun_prop) hy

theorem entries (hA : Uniform α A (disk n R)) :
    ∃ B : ℝ≥0, ∀ i j k, (∀ x ∈ ball (0 : E n) R, |principal n (A i x) j k| ≤ B) ∧
       HolderOnWith B α (fun x => principal n (A i x) j k) (ball 0 R) := by
  obtain ⟨K,M,hM⟩ := @Uniform.linear ι n R α _ (Mat n) _ _ _ _ A
    (inferInstanceAs (FiniteDimensional ℝ (DualMat n))) hA (principal n)
  refine ⟨max M K,fun i j k => ⟨fun x hx => ?_,?_⟩⟩
  · rw [← Real.norm_eq_abs]
    refine (Matrix.norm_apply_le_norm _ (i:=j) (j:=k)).trans ?_
    exact ((hM i).2 _ (ball_subset_closedBall hx)).trans (NNReal.coe_le_coe.mpr (le_max_left _ _))
  refine HolderOnWith.mono_const (HolderOnWith.of_dist_le ?_) (le_max_right _ _)
  intro x hx y hy
  refine le_trans ?_ ((hM i).1.dist_le (ball_subset_closedBall hx) (ball_subset_closedBall hy))
  rw [dist_eq_norm,dist_eq_norm]
  exact Matrix.norm_apply_le_norm _ (i:=j) (j:=k)

set_option maxHeartbeats 800000 in
theorem dirichlet (hn : 0 < n) (hr : RangeCondition R α) (hl : 0 < l) (hL : l ≤ L)
    (hell : ∀ i x, x ∈ disk n R → EllipticBounds l L (A i x))
    (hA : Uniform α A (disk n R))
    (hu : ∀ i, C2 R (U i)) (hur : ∀ i, Regular R α 2 (U i))
    (hd : Uniform α (fun i => fderiv ℝ (U i)) (disk n R))
    (hf : Uniform α (principalTrace A U) (disk n R))
    (hb : ∀ i x, ‖x‖ = R → U i x = 0) : Uniform α (fun i => D2 (U i)) (disk n R) := by
  obtain ⟨M,hM⟩ := entries hA
  obtain ⟨K,B,hB⟩ := hf
  let N := max K B
  obtain ⟨C,_,hC⟩ := PDE.schauder_boundary_c2alpha_zero_boundary_estimate hn hr.low hr.high
    (PDE.isC2AlphaDomain_ball hn (0:E n) hr.pos hr.high.le) hl hL M.coe_nonneg
  have he : closure (ball (0:E n) R) = disk n R := closure_ball _ hr.pos.ne'
  refine hessian_uniform hr.pos hu hd (K:=(C*N).toNNReal) ?_
  intro i
  have hc : Regular R α 0 (D2 (U i)) :=
    ((hur i).diff hr.pos fun _ hx => (hu i).diff hx).diff hr.pos fun _ hx => (hu i).diffD hx
  obtain ⟨D,hD⟩ := hc.holds
  have hi : PDE.UniformlyEllipticOn (ball (0:E n) R) (fun x => principal n (A i x)) l L := by
    refine ⟨hl,hL,fun x hx => ?_⟩
    have hg := hell i x (ball_subset_closedBall hx)
    exact ⟨fun a => by rw [Matrix.toQuadraticForm'_apply]; exact hg.1 a,fun a b => hg.2 b a⟩
  have hop : PDE.nonDivergenceOp (fun x => principal n (A i x)) 0 0 (U i) =
      principalTrace A U i := by
    ext x
    dsimp only [principalTrace]
    rw [contract_eq]
    simp [PDE.nonDivergenceOp,D2,e]
  have h := hC (u:=U i) (b:=0) (c:=0) (Mf:=N) hi (by simpa using hM i)
    ⟨by simp,HolderOnWith.of_dist_le (by simp; intros; positivity)⟩ ⟨by simp,HolderOnWith.of_dist_le (by simp; intros; positivity)⟩
    (by simp) N.coe_nonneg (by rw [he]; exact (hur i).cont hr.low)
    (fun _ hx => (hu i _ (ball_subset_closedBall hx)).contDiffWithinAt)
    ⟨D,HolderOnWith.of_dist_le fun x hx y hy => by
      rw [iterated_two_dist]
      exact hD.dist_le (ball_subset_closedBall hx) (ball_subset_closedBall hy)⟩
    (by rw [frontier_ball _ hr.pos.ne']; exact fun _ hx => hb i _ (by simpa [mem_sphere] using hx))
    (by
      rw [hop]
      exact fun x hx => ((hB i).2 _ (ball_subset_closedBall hx)).trans
        (NNReal.coe_le_coe.mpr (le_max_right _ _)))
    (by
      rw [hop,Real.toNNReal_coe]
      exact ((hB i).1.mono ball_subset_closedBall).mono_const (le_max_left _ _))
  refine extend_holder hr.pos (hc.cont hr.low) (HolderOnWith.of_dist_le ?_)
  intro x hx y hy
  rw [← iterated_two_dist]
  exact h.2.dist_le hx hy

end CapillaryLp.DiskSpace.LLN.Oblique
