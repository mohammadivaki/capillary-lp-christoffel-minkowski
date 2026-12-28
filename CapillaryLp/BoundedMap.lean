import CapillaryLp.DerivativeBounds

/-! # The chain rule for uniform families -/
noncomputable section

open Set Metric Filter Topology TauCeti
open scoped NNReal RealInnerProductSpace ContDiff

namespace CapillaryLp.DiskSpace

variable {ι : Type} {n : ℕ} {R : ℝ} {α : ℝ≥0} {x y : E n}
    {X Y Z : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] {F H : ι → E n → X} {G : ι → E n → Y}
    {V : E n → E n} {m : ℕ}

variable {d : Orders n}

theorem Uniform.image_compact [FiniteDimensional ℝ X] (h : Uniform α F (disk n R)) :
    ∃ K : Set X, IsCompact K ∧ ∀ i, MapsTo (F i) (disk n R) K := by
  let _ := FiniteDimensional.proper ℝ X
  obtain ⟨_,M,hh⟩ := h
  exact ⟨_,isCompact_closedBall (0:X) M,fun i _ hx => mem_closedBall_zero_iff.mpr ((hh i).2 _ hx)⟩

theorem Uniform.map_compact {K : Set X} {g : X → Y} (h : Uniform α F (disk n R))
    (hK : IsCompact K) (hm : ∀ i, MapsTo (F i) (disk n R) K)
    (hg : ∀ y ∈ K, ContDiffAt ℝ ∞ g y) : Uniform α (fun i x => g (F i x)) (disk n R) := by
  obtain ⟨L,hL⟩ := compact_lipschitz (f:=g) hK fun y hy => (hg y hy).of_le (by simp)
  obtain ⟨B,hB⟩ := hK.exists_bound_of_continuousOn hL.continuousOn
  obtain ⟨C,hC⟩ := h.holder
  exact ⟨L*C,B.toNNReal,fun i => ⟨holds_comp (hC i) hL (hm i),
    fun _ hx => (hB _ (hm i hx)).trans (Real.le_coe_toNNReal _)⟩⟩

theorem Bounded.map_compact [FiniteDimensional ℝ X] {K : Set X} {g : X → Y}
    (h : Bounded R α d F) (hK : IsCompact K) (hm : ∀ i, MapsTo (F i) (disk n R) K)
    (hg : ∀ y ∈ K, ContDiffAt ℝ ∞ g y) :
    Bounded R α d (fun i x => g (F i x)) := by
  induction d generalizing X with
  | base =>
    exact ⟨h.range,fun i x hx => (hg _ (hm i hx)).comp x (h.smooth i x hx),
      h.uniform.map_compact hK hm hg⟩
  | all _ ih => exact fun j => ih j (h j) hK hm hg
  | next s d ih =>
    refine ⟨ih h.1 hK hm hg,fun V hV hs => ?_⟩
    have hd := h.2 V hV hs
    obtain ⟨L,hL,hl⟩ := hd.uniform.image_compact
    have he := ih (g:=fun p : X × X => fderiv ℝ g p.1 p.2) (h.1.prod hd)
      (hK.prod hL) (fun i _ hx => ⟨hm i hx,hl i hx⟩)
      (fun p hp => (((hg _ hp.1).fderiv_right (m:=∞) (by simp)).comp p contDiffAt_fst).clm_apply
        contDiffAt_snd)
    refine he.congr (field_smooth hV (ih h.1 hK hm hg).smooth) ?_
    intro i x hx
    dsimp only [fieldD]
    have hc := ((hg _ (hm i hx)).differentiableAt (by simp)).hasFDerivAt.comp x
      ((h.smooth i _ hx).differentiableAt (by simp)).hasFDerivAt
    change _ = fderiv ℝ (g ∘ F i) x (V x)
    rw [hc.fderiv]
    rfl

theorem Bounded.post [FiniteDimensional ℝ X] {g : X → Y} (h : Bounded R α d F)
    (hg : ContDiff ℝ ∞ g) : Bounded R α d (fun i x => g (F i x)) := by
  obtain ⟨K,hK,hm⟩ := h.uniform.image_compact
  exact h.map_compact hK hm (fun _ _ => hg.contDiffAt)

theorem invariant {f : E n → X} (h : RangeCondition R α)
    (hf : Smooth R f) (d : Orders n) : Bounded R α d (fun _ : ι => f) := by
  induction d generalizing f with
  | base =>
    exact ⟨h,fun _ => hf,(holds_c1 h.high.le (disk_compact n R)
      (fun _ hx => (hf _ hx).of_le (by simp))).uniform h.low (disk_compact n R)⟩
  | all _ ih => exact fun j => ih j hf
  | next s d ih =>
    exact ⟨ih hf,fun V hV _ => ih (f:=fun x => fderiv ℝ f x (V x))
      (fun _ hx => (smooth_d hf _ hx).clm_apply (hV _ hx))⟩

theorem Bounded.constant {f : ι → X} {M : ℝ≥0} (h : RangeCondition R α)
    (hf : ∀ i, ‖f i‖ ≤ M) (d : Orders n) : Bounded R α d (fun i _ => f i) := by
  induction d with
  | base => exact ⟨h,fun _ _ _ => contDiffAt_const,0,M,fun i =>
      ⟨HolderOnWith.of_dist_le (by simp),fun _ _ => hf i⟩⟩
  | all _ ih => exact fun j => ih j
  | next s d ih =>
    refine ⟨ih,fun V _ _ => ?_⟩
    exact (invariant (ι:=ι) (f:=fun _ => (0:X)) h (fun _ _ => contDiffAt_const) d).eq
      fun _ _ => by simp [fieldD]

end CapillaryLp.DiskSpace

