import CapillaryLp.HolderPatch

/-! # Common Hölder and supremum bounds for a family of functions -/
noncomputable section

open Set Metric Filter Topology TauCeti
open scoped NNReal RealInnerProductSpace ContDiff

namespace CapillaryLp.DiskSpace

variable {n : ℕ} {R : ℝ} {α β : ℝ≥0} {x y : E n}

variable {ι : Type*} {X Y Z : Type*} [NormedAddCommGroup X] [NormedAddCommGroup Y]
  [NormedAddCommGroup Z] {s : Set X} {f : ι → X → Y} {g : ι → X → Z}

def Uniform (α : ℝ≥0) (f : ι → X → Y) (s : Set X) : Prop :=
  ∃ K M : ℝ≥0, ∀ i, HolderOnWith K α (f i) s ∧ ∀ x ∈ s, ‖f i x‖ ≤ M

theorem Uniform.holder (h : Uniform α f s) : ∃ K, ∀ i, HolderOnWith K α (f i) s := by
  obtain ⟨K,_,h⟩ := h
  exact ⟨K,fun i => (h i).1⟩

theorem Holds.uniform {F : X → Y} (h : Holds α F s) (hα : 0 < α) (hs : IsCompact s) :
    Uniform α (fun _ : ι => F) s := by
  obtain ⟨M,hM⟩ := hs.exists_bound_of_continuousOn (h.cont hα)
  obtain ⟨K,hK⟩ := h
  exact ⟨K,M.toNNReal,fun _ => ⟨hK,fun x hx => (hM x hx).trans (Real.le_coe_toNNReal _)⟩⟩

theorem Uniform.congr {f' : ι → X → Y} (h : Uniform α f s) (he : ∀ i, EqOn (f i) (f' i) s) :
    Uniform α f' s := by
  obtain ⟨K,M,h⟩ := h
  exact ⟨K,M,fun i => ⟨(h i).1.congr (he i),fun x hx => by rw [← he i hx]; exact (h i).2 _ hx⟩⟩

theorem Uniform.prod (hf : Uniform α f s) (hg : Uniform α g s) :
    Uniform α (fun i x => (f i x,g i x)) s := by
  obtain ⟨K,M,h⟩ := hf
  obtain ⟨L,N,h'⟩ := hg
  refine ⟨max K L,max M N,fun i => ⟨(h i).1.prodMk (h' i).1,fun x hx => ?_⟩⟩
  rw [Prod.norm_def,NNReal.coe_max]
  exact max_le_max ((h i).2 _ hx) ((h' i).2 _ hx)

theorem Uniform.post [NormedSpace ℝ Y] [NormedSpace ℝ Z] [ProperSpace Y] {F : Y → Z}
    (h : Uniform α f s) (hF : ContDiff ℝ 1 F) :
    Uniform α (fun i x => F (f i x)) s := by
  obtain ⟨K,M,h⟩ := h
  have hc := isCompact_closedBall (0:Y) (M:ℝ)
  obtain ⟨L,hL⟩ := compact_lipschitz hc (f:=F) (fun _ _ => hF.contDiffAt)
  obtain ⟨N,hN⟩ := hc.exists_bound_of_continuousOn hL.continuousOn
  have hm (i : ι) : MapsTo (f i) s (closedBall 0 (M:ℝ)) :=
    fun _ hx => mem_closedBall_zero_iff.mpr ((h i).2 _ hx)
  exact ⟨L*K,N.toNNReal,fun i => ⟨holds_comp (h i).1 hL (hm i),
    fun _ hx => (hN _ (hm i hx)).trans (Real.le_coe_toNNReal _)⟩⟩

theorem Uniform.pre {F : Z → X} {t : Set Z} {L : ℝ≥0} (h : Uniform α f s)
    (hF : LipschitzOnWith L F t) (hm : MapsTo F t s) :
    Uniform α (fun i x => f i (F x)) t := by
  obtain ⟨K,M,h⟩ := h
  exact ⟨_,M,fun i => ⟨(h i).1.comp_lipschitzOnWith hF hm,fun _ hx => (h i).2 _ (hm hx)⟩⟩

theorem Uniform.add {u v : ι → X → ℝ} (hu : Uniform α u s) (hv : Uniform α v s) :
    Uniform α (fun i x => u i x + v i x) s :=
  (hu.prod hv).post (F:=fun p : ℝ × ℝ => p.1 + p.2) (contDiff_fst.add contDiff_snd)

theorem Uniform.sub {u v : ι → X → ℝ} (hu : Uniform α u s) (hv : Uniform α v s) :
    Uniform α (fun i x => u i x - v i x) s :=
  (hu.prod hv).post (F:=fun p : ℝ × ℝ => p.1 - p.2) (contDiff_fst.sub contDiff_snd)

theorem Uniform.mul {u v : ι → X → ℝ} (hu : Uniform α u s) (hv : Uniform α v s) :
    Uniform α (fun i x => u i x * v i x) s :=
  (hu.prod hv).post (F:=fun p : ℝ × ℝ => p.1 * p.2) (contDiff_fst.mul contDiff_snd)

theorem Uniform.pre_inv {f : ι → E n → Y} (h : Uniform α f (disk n R)) (hR : 0 < R) :
    Uniform α (fun i x => f i (invPt R x)) (annulus n R) := by
  obtain ⟨_,hi⟩ := compact_lipschitz (f:=invPt R) (annulus_compact n R)
    (fun _ hx => invPt_cd hR (outer_ne hR hx.2))
  exact h.pre hi (fun _ hx => invPt_mem hR hx.2)

end CapillaryLp.DiskSpace

