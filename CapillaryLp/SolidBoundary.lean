import CapillaryLp.TopArea

/-! # The surface and the bottom face exhaust the boundary -/
noncomputable section

open Set Metric Filter Topology
open scoped RealInnerProductSpace ContDiff

namespace CapillaryLp

variable {n : ℕ} {R : ℝ} {u v : E n → ℝ} {x y : E n}

open MeasureTheory Steiner
open scoped ENNReal

variable {K : Solid (n+1)} {z p : Space n} {S : Set (E n)} {k j : ℕ} {r : ℝ}

variable {f g : E n → ℝ} {e : E n → E (n+1)} {W : Set (E (n+1))}

variable {q d : E (n+1)} {a b : ℝ}

def ground (n : ℕ) := {q : E (n+1) | ⟪q,vertical n⟫ = 0}
def baseFace (R : ℝ) (u : E n → ℝ) := (solid R u : Set (E (n+1))) ∩ ground n
def horizontal (x : E n) := ambient n (x,0)

theorem horizontal_isometry (n : ℕ) : Isometry (horizontal (n:=n)) := by
  apply Isometry.of_dist_eq
  intro x y
  rw [dist_eq_norm,dist_eq_norm,horizontal,horizontal,← map_sub]
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [ambient_norm_sq]
  simp

theorem baseFace_image (hn : 0 < n) (hR : 0 < R) (hu : Cap R u) :
    baseFace R u = horizontal '' footprint R u := by
  ext q
  constructor
  · rintro ⟨hq,hg⟩
    obtain ⟨⟨x,t⟩,rfl⟩ := (ambient n).surjective q
    change ⟪ambient n (x,t),vertical n⟫ = 0 at hg
    rw [vertical_component] at hg
    change t = 0 at hg
    subst t
    exact ⟨x,(base_mem hn hR hu).mp hq,rfl⟩
  · rintro ⟨x,hx,rfl⟩
    exact ⟨(base_mem hn hR hu).mpr hx,vertical_component (x,0)⟩

theorem baseFace_area (hn : 0 < n) (hR : 0 < R) (hu : Cap R u) :
    μHE[n] (baseFace R u) = volume (footprint R u) := by
  rw [baseFace_image hn hR hu,(horizontal_isometry n).euclideanHausdorffMeasure_image,
    ← InnerProductSpace.euclideanHausdorffMeasure_eq_volume,finrank_euclideanSpace_fin]

theorem supporting_frontier (hd : ‖d‖ = 1) (hq : d ∈ supportingNormals K q) :
    q ∈ frontier (K : Set (E (n+1))) := by
  refine ⟨subset_closure hq.1,fun hi => ?_⟩
  obtain ⟨r,hr,hb⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hi)
  have he : q + (r/2) • d ∈ ball q r := by
    rw [mem_ball,dist_eq_norm,add_sub_cancel_left,norm_smul,hd,mul_one,
      Real.norm_of_nonneg (by positivity)]
    linarith
  have hh := hq.2 _ (hb he)
  rw [inner_add_left,real_inner_smul_left,real_inner_self_eq_norm_sq,hd,one_pow,mul_one] at hh
  linarith

theorem strict_body_interior (hR : 0 < R) (hu : C2 R u) (hz : 0 < z.2)
    (hs : ∀ x ∈ disk n R, plane z x < u x) : z ∈ interior (body R u) := by
  let : CompactSpace (disk n R) := isCompact_iff_compactSpace.mp (disk_compact n R)
  let A := {p : Space n × (disk n R) | 0 < p.1.2 ∧ plane p.1 p.2 < u p.2}
  have hc : Continuous (fun p : Space n × (disk n R) => u p.2) :=
    (continuousOn_iff_continuous_domRestrict.mp hu.cont).comp continuous_snd
  have ho : IsOpen A := by
    change IsOpen ({p : Space n × (disk n R) | 0 < p.1.2} ∩ {p | plane p.1 p.2 < u p.2})
    refine (isOpen_lt continuous_const continuous_fst.snd).inter (isOpen_lt ?_ hc)
    exact (continuous_fst.fst.inner continuous_snd.subtypeVal).add continuous_fst.snd
  obtain ⟨s,t,ho',_,hs',ht',he⟩ := generalized_tube_lemma
    (isCompact_singleton (x:=z)) isCompact_univ ho (by
      rintro ⟨p,x⟩ ⟨hp,_⟩
      change p = z at hp
      subst p
      exact ⟨hz,hs _ x.2⟩)
  refine interior_maximal ?_ ho' (hs' (mem_singleton _))
  intro p hp
  have ha (x) (hx : x ∈ disk n R) := he (show (p,⟨x,hx⟩) ∈ s ×ˢ t from ⟨hp,ht' (mem_univ _)⟩)
  exact ⟨(ha _ (zero_mem_disk n hR.le)).1.le,fun x hx => (ha _ hx).2.le⟩

theorem Cap.nonempty_interior (hu : Cap R u) (hn : 0 < n) (hR : 0 < R) :
    (interior (solid R u : Set (E (n+1)))).Nonempty := by
  rw [coe_solid hn hR hu]
  change (interior ((ambient n).toHomeomorph '' body R u)).Nonempty
  rw [← Homeomorph.image_interior]
  have h := hu.height_pos (x:=0) hn (by simpa)
  have he : (gradient u 0,height u 0 / 2) ∈ interior (body R u) := by
    refine strict_body_interior hR hu.reg (half_pos h) fun x hx => ?_
    exact lt_of_lt_of_le (add_lt_add_right (half_lt_self h) ⟪gradient u 0,x⟫)
      (hu.le (zero_mem_disk n hR.le) hx)
  exact (show (interior (body R u)).Nonempty from ⟨_,he⟩).image _

theorem solid_frontier (hn : 0 < n) (hR : 0 < R) (hu : Cap R u) :
    frontier (solid R u : Set (E (n+1))) = sheet R u ∪ baseFace R u := by
  ext q
  constructor
  · intro hq
    have hz := (solid R u).isClosed.frontier_subset hq
    obtain ⟨z,rfl⟩ := (ambient n).surjective q
    have hm := (mem_solid hn hR hu).mp hz
    rcases hm.1.eq_or_lt with h|h
    · exact Or.inr ⟨hz,(vertical_component z).trans h.symm⟩
    left
    by_contra hc
    have he (x) (hx : x ∈ disk n R) : plane z x < u x := by
      exact (hm.2 _ hx).lt_of_ne (fun he => hc
        ⟨_,hx,congrArg (ambient n) (graph_contact hR hu.reg hu.robin hm hx he).symm⟩)
    apply hq.2
    rw [coe_solid hn hR hu]
    change (ambient n).toHomeomorph z ∈ interior ((ambient n).toHomeomorph '' body R u)
    rw [← Homeomorph.image_interior]
    exact mem_image_of_mem _ (strict_body_interior hR hu.reg h he)
  · rintro (⟨x,hx,rfl⟩|hb)
    · apply supporting_frontier (direction_unit x)
      have hh := ((solid_patch hn hR hu).exposed hx one_pos).mpr rfl
      rw [one_smul] at hh
      exact hh
    · apply supporting_frontier (show ‖-vertical n‖ = 1 by rw [norm_neg,vertical_unit])
      rw [baseFace_image hn hR hu] at hb
      obtain ⟨x,hx,rfl⟩ := hb
      have hh := (bottom_face hn hR hu one_pos (q:=horizontal x)).mpr ⟨x,hx,rfl⟩
      rw [one_smul] at hh
      exact hh

theorem sheet_base_intersection (hn : 0 < n) (hR : 0 < R) (hu : Cap R u) :
    sheet R u ∩ baseFace R u = rim R u := by
  ext q
  constructor
  · rintro ⟨⟨x,hx,rfl⟩,_,hh⟩
    have he : height u x = 0 := (position_vertical u x).symm.trans hh
    exact ⟨x,mem_sphere_zero_iff_norm.mpr ((mem_disk.mp hx).eq_or_lt.resolve_right
      fun h => (hu.height_pos hn h).ne' he),rfl⟩
  · rintro ⟨x,hx,rfl⟩
    have hm : x ∈ disk n R := sphere_subset_closedBall hx
    exact ⟨⟨x,hm,rfl⟩,(solid_patch hn hR hu).mem _ hm,
      (position_vertical u x).trans (height_boundary hu.robin (mem_sphere_zero_iff_norm.mp hx))⟩

end CapillaryLp

