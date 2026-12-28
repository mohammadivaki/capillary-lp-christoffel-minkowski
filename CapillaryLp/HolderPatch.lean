import CapillaryLp.Bundle

/-! # Hölder estimates across the sphere -/
noncomputable section

open Set Metric Filter Topology TauCeti
open scoped NNReal RealInnerProductSpace ContDiff

namespace CapillaryLp.DiskSpace

variable {n : ℕ} {R : ℝ} {α β : ℝ≥0} {x y : E n}

variable {X Y Z : Type*} [NormedAddCommGroup X] [NormedAddCommGroup Y] [NormedAddCommGroup Z]
    {s : Set X} {K L : ℝ≥0}

def Holds (α : ℝ≥0) (f : X → Y) (s : Set X) := ∃ K, HolderOnWith K α f s

theorem Holds.cont {f : X → Y} (hf : Holds α f s) (hα : 0 < α) : ContinuousOn f s := by
  obtain ⟨_,h⟩ := hf
  exact h.continuousOn hα

theorem Holds.prod {f : X → Y} {g : X → Z} (hf : Holds α f s) (hg : Holds α g s) :
    Holds α (fun x => (f x,g x)) s := by
  obtain ⟨_,h⟩ := hf
  obtain ⟨_,h'⟩ := hg
  exact ⟨_,h.prodMk h'⟩

theorem Holds.congr {f g : X → Y} (hf : Holds α f s) (he : EqOn f g s) :
    Holds α g s := hf.imp fun _ h => h.congr he

theorem Holds.clm [NormedSpace ℝ Y] [NormedSpace ℝ Z] {f : X → Y}
    (hf : Holds α f s) (T : Y →L[ℝ] Z) : Holds α (fun x => T (f x)) s := by
  obtain ⟨_,h⟩ := hf
  exact ⟨_,T.lipschitzWith.comp_holderOnWith h⟩

theorem compact_lipschitz [NormedSpace ℝ X] [NormedSpace ℝ Y]
    {f : X → Y} (hs : IsCompact s) (hf : ∀ x ∈ s, ContDiffAt ℝ 1 f x) :
    ∃ C, LipschitzOnWith C f s := by
  apply LocallyLipschitzOn.exists_lipschitzOnWith_of_compact hs
  intro x hx
  obtain ⟨C,t,ht,h⟩ := (hf x hx).exists_lipschitzOnWith
  exact ⟨C,t,mem_nhdsWithin_of_mem_nhds ht,h⟩

theorem holds_c1 [NormedSpace ℝ X] [NormedSpace ℝ Y] {f : X → Y}
    (ha : α ≤ 1) (hs : IsCompact s) (hf : ∀ x ∈ s, ContDiffAt ℝ 1 f x) :
    Holds α f s := by
  obtain ⟨K,h⟩ := compact_lipschitz hs hf
  obtain ⟨B,hb⟩ := hs.exists_bound_of_continuousOn h.continuousOn
  exact ⟨_,h.holderOnWith_of_norm_le
    (M:=B.toNNReal) (fun x hx => (hb x hx).trans (Real.le_coe_toNNReal _)) ha⟩

theorem holds_comp {f : X → Y} {g : Y → Z} {t : Set Y}
    (h : HolderOnWith K α f s) (hg : LipschitzOnWith L g t) (hm : MapsTo f s t) :
    HolderOnWith (L*K) α (fun x => g (f x)) s := by
  refine HolderOnWith.of_dist_le fun x hx y hy => ?_
  apply (hg.dist_le_mul _ (hm hx) _ (hm hy)).trans
  rw [NNReal.coe_mul,mul_assoc]
  exact mul_le_mul_of_nonneg_left (h.dist_le hx hy) (by positivity)

theorem Holds.comp [NormedSpace ℝ Y] [NormedSpace ℝ Z] {f : X → Y} {g : Y → Z}
    (hf : Holds α f s) (hα : 0 < α) (hs : IsCompact s)
    (hg : ∀ x ∈ s, ContDiffAt ℝ 1 g (f x)) :
    Holds α (fun x => g (f x)) s := by
  obtain ⟨L,hL⟩ := compact_lipschitz (hs.image_of_continuousOn (hf.cont hα))
    (f:=g) (by rintro _ ⟨x,hx,rfl⟩; exact hg _ hx)
  obtain ⟨K,h⟩ := hf
  exact ⟨_,holds_comp h hL (mapsTo_image _ _)⟩

theorem Holds.pre {f : Y → Z} {g : X → Y} {t : Set Y}
    (hf : Holds α f t) (hg : LipschitzOnWith L g s) (hm : MapsTo g s t) :
    Holds α (fun x => f (g x)) s := by
  obtain ⟨_,h⟩ := hf
  exact ⟨_,h.comp_lipschitzOnWith hg hm⟩

def annulus (n : ℕ) (R : ℝ) := disk n (2*R) ∩ outer n R

theorem annulus_compact (n : ℕ) (R : ℝ) : IsCompact (annulus n R) :=
  (disk_compact n _).inter_right (outer_closed _ _)

theorem rim_intersection (hx : x ∈ disk n R) (hy : y ∈ outer n R) :
    ∃ z, ‖z‖ = R ∧ dist x z ≤ dist x y ∧ dist z y ≤ dist x y := by
  have he := (convex_segment x y).isPreconnected.intermediate_value
    (left_mem_segment ℝ x y) (right_mem_segment ℝ x y) continuous_norm.continuousOn
  obtain ⟨z,hz,hR⟩ := he (show R ∈ Icc ‖x‖ ‖y‖ from ⟨mem_disk.mp hx,hy⟩)
  exact ⟨z,hR,by rw [dist_comm]; exact mem_closedBall.mp (segment_subset_closedBall_left x y hz),
    mem_closedBall.mp (segment_subset_closedBall_right x y hz)⟩

theorem holder_across {f : E n → Y} (hR : 0 < R)
    (hf : HolderOnWith K α f (disk n R)) (hg : HolderOnWith L α f (annulus n R)) :
    HolderOnWith (K + L) α f (disk n (2*R)) := by
  have hc {x y : E n} (hx : x ∈ disk n R) (hy : y ∈ annulus n R) :
      dist (f x) (f y) ≤ ((K+L:ℝ≥0):ℝ) * dist x y ^ (α:ℝ) := by
    obtain ⟨z,hz,hxz,hzy⟩ := rim_intersection hx hy.2
    have hz' : z ∈ annulus n R :=
      ⟨mem_disk.mpr (by rw [hz]; linarith),hz.ge⟩
    rw [NNReal.coe_add,add_mul]
    refine (dist_triangle _ (f z) _).trans (add_le_add
      ((hf.dist_le hx (mem_disk.mpr hz.le)).trans ?_) ((hg.dist_le hz' hy).trans ?_)) <;> gcongr
  refine HolderOnWith.of_dist_le fun x hx y hy => ?_
  by_cases hi : x ∈ disk n R
  · by_cases hj : y ∈ disk n R
    · exact (hf.mono_const (show K ≤ K+L by simp)).dist_le hi hj
    · exact hc hi ⟨hy,(lt_of_not_ge (mt mem_disk.mpr hj)).le⟩
  have ho : x ∈ annulus n R := ⟨hx,(lt_of_not_ge (mt mem_disk.mpr hi)).le⟩
  by_cases hj : y ∈ disk n R
  · rw [dist_comm (f x),dist_comm x]; exact hc hj ho
  · exact (hg.mono_const (show L ≤ K+L by simp)).dist_le ho ⟨hy,(lt_of_not_ge (mt mem_disk.mpr hj)).le⟩

end CapillaryLp.DiskSpace

