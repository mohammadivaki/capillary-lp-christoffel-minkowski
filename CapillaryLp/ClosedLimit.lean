import CapillaryLp.ClosedAlgebra

/-! # Closedness of bounded Hölder balls under pointwise convergence -/
noncomputable section

open Set Metric Filter Topology TauCeti
open scoped NNReal RealInnerProductSpace ContDiff

namespace CapillaryLp.DiskSpace

variable {ι : Type} {n : ℕ} {R : ℝ} {α : ℝ≥0} {x y : E n}
    {X Y Z : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {f f' : E n → X} {g : E n → Y} {D : E n → E n →L[ℝ] X} {m j : ℕ}
    {u v : E n → ℝ} {a b : E n}

variable {U : ℕ → E n → X} {G : ℕ → E n → E n →L[ℝ] X}

omit [NormedSpace ℝ X] in
theorem Uniform.limit (h : Uniform α U (disk n R))
    (hf : ∀ x ∈ disk n R, Tendsto (fun j => U j x) atTop (𝓝 (f x))) :
    Holds α f (disk n R) := by
  obtain ⟨K,hK⟩ := h.holder
  refine ⟨K,HolderOnWith.of_dist_le (fun x hx y hy => ?_)⟩
  exact le_of_tendsto ((hf x hx).dist (hf y hy)) (Eventually.of_forall fun j => (hK j).dist_le hx hy)

theorem Uniform.subseq [FiniteDimensional ℝ X] (hα : 0 < α) (h : Uniform α U (disk n R)) :
    ∃ f : E n → X, ∃ w : ℕ → ℕ, StrictMono w ∧
      TendstoUniformlyOn (fun i => U (w i)) f atTop (disk n R) := by
  obtain ⟨K,M,h⟩ := h
  let v (i : ℕ) := pack α ((h i).1.continuousOn hα) (h i).1
  let T := HolderSpace.inclusionL (X:=disk n R) (Y:=X) hα.le
  let _ := FiniteDimensional.proper ℝ X
  have hc := (HolderSpace.isCompactOperator_inclusionL (X:=disk n R) (Y:=X)
    hα).isCompact_closure_image_closedBall ((M:ℝ)+K)
  obtain ⟨z,_,w,hw,ht⟩ := hc.tendsto_subseq (x:=fun j => T (v j))
    (fun j => subset_closure (mem_image_of_mem _
      (mem_closedBall_zero_iff.mpr (pack_bound _ _ M.coe_nonneg (h j).2))))
  refine ⟨raw z,w,hw,?_⟩
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp (raw_limit ht) ε hε] with i hi
  intro x hx
  have he := hi x hx
  rw [raw_apply _ hx,raw_apply _ hx] at he
  rw [raw_apply _ hx]
  exact he

omit [NormedSpace ℝ X] in
theorem Uniform.subsequence (h : Uniform α U (disk n R)) (w : ℕ → ℕ) :
    Uniform α (fun i => U (w i)) (disk n R) := by
  obtain ⟨K,M,h⟩ := h
  exact ⟨K,M,fun i => h (w i)⟩

theorem uniform_closed [FiniteDimensional ℝ X] (hα : 0 < α)
    (hu : Uniform α U (disk n R)) (hg : Uniform α G (disk n R))
    (hd : ∀ i, ∀ x ∈ disk n R, HasFDerivWithinAt (U i) (G i x) (disk n R) x)
    (hr : ∀ g (w : ℕ → ℕ), StrictMono w → TendstoUniformlyOn (fun j => G (w j)) g atTop (disk n R) →
      Regular R α m g)
    (hf : ∀ x ∈ disk n R, Tendsto (fun j => U j x) atTop (𝓝 (f x))) :
    Regular R α (m+1) f := by
  obtain ⟨g,w,hw,hl⟩ := hg.subseq hα
  exact ⟨hu.limit hf,g,hr g w hw hl,fun _ hx =>
    (disk_convex n R).hasFDerivWithinAt_of_tendstoLocallyUniformlyOn hl.tendstoLocallyUniformlyOn
      (fun i => hd (w i)) (fun _ hy => (hf _ hy).comp hw.tendsto_atTop) hx⟩

theorem uniform_closed_two {V : ℕ → E n → ℝ} (hα : 0 < α)
    (hc : ∀ i, C2 R (V i)) (hv : Uniform α V (disk n R))
    (hg : Uniform α (fun i => fderiv ℝ (V i)) (disk n R))
    (hh : Uniform α (fun i => D2 (V i)) (disk n R))
    (hf : ∀ x ∈ disk n R, Tendsto (fun j => V j x) atTop (𝓝 (u x))) :
    Regular R α 2 u := by
  refine uniform_closed (m:=1) hα hv hg
    (fun i _ hx => ((hc i).diff hx).hasFDerivAt.hasFDerivWithinAt) ?_ hf
  intro g w _ hw
  refine uniform_closed (m:=0) hα (hg.subsequence w) (hh.subsequence w)
    (fun i _ hx => ((hc (w i)).diffD hx).hasFDerivAt.hasFDerivWithinAt)
    ?_ (fun _ hx => hw.tendsto_at hx)
  exact fun z v _ ht => ((hh.subsequence w).subsequence v).limit fun _ hx => ht.tendsto_at hx


end CapillaryLp.DiskSpace

