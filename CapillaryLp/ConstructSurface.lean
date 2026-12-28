import CapillaryLp.HeightExtension

/-! # Local charts of the reconstructed surface, including its boundary -/
noncomputable section

open Set Metric Filter Topology
open scoped RealInnerProductSpace ContDiff

namespace CapillaryLp

variable {n : ℕ} {R : ℝ} {u v : E n → ℝ} {x y : E n}

variable {S T Ω : Set (E n)} {F G : E n → E n} {f g : E n → ℝ} {θ : ℝ} {k : ℕ}

open MeasureTheory

variable {p : ℝ} {φ s : E n → ℝ} {Γ : Set (E (n+1))} {X : E n → Space n}

variable {K : Solid (n+1)} {q d e₀ : E (n+1)} {ν : E (n+1) → E (n+1)}

theorem slide_coord (G : E n → E n) (u : E n → ℝ) (x : E n) :
    (G ∘ Prod.fst ∘ (ambient n).symm) (position u x) = G (gradient u x) := by
  simp [position,point]

theorem Cap.local_chart (hu : Cap R u) (hs : Smooth R u) (hR : 0 < R) (hx : x ∈ disk n R) :
    Nonempty (SurfaceChart (sheet R u) (outerNormal R u) (position u x)) := by
  obtain ⟨G,hG⟩ := (hu.potential hs).inverse
  let Y := G ∘ Prod.fst ∘ (ambient n).symm
  have he (z) : Y (position u z) = G (gradient u z) := slide_coord G u z
  have hn (z) (hz : z ∈ disk n R) : outerNormal R u (position u z) = direction z := by
    rw [outerNormal,normalIndex_position hu hz]
  refine ⟨⟨x,position u,Y,direction,rfl,(he x).trans (hG.apply hx),(hn x hx).symm,
    (ambient n).contDiff.contDiffAt.comp _ (hs.point _ hx),?_,(direction_smooth n).contDiffAt,
    ?_,?_,?_,?_,?_,?_⟩⟩
  · have hg : ContDiffAt ℝ ∞ G ((Prod.fst ∘ (ambient n).symm) (position u x)) := by
      simpa only [Function.comp_apply,position,ContinuousLinearEquiv.symm_apply_apply,point]
        using hG.inverse _ hx
    exact hg.comp _ (contDiffAt_fst.comp _ (ambient n).symm.contDiff.contDiffAt)
  · filter_upwards [hG.left _ hx] with z hz
    exact (he _).trans hz
  · filter_upwards [self_mem_nhdsWithin] with q hq
    obtain ⟨y,hy,rfl⟩ := hq
    rw [he,hG.apply hy,hn _ hy]
    exact ⟨rfl,rfl⟩
  · filter_upwards [hu.cut_near hR hx] with y hy
    intro ht
    have hm := hy ((position_vertical u y) ▸ (show 0 ≤ ⟪position u y,vertical n⟫ from ht))
    exact ⟨⟨_,hm,rfl⟩,(hn _ hm).symm⟩
  · intro a
    rw [hn _ hx,D_position_ambient (hu.reg _ hx),direction,ambient_inner,dot_tangent (hu.reg _ hx)]
  · intro a
    rw [hn _ hx,D_direction,direction,ambient_inner]
    nth_rw 1 [normal_eq_point n]
    exact dot_tangent (w_cd2 x) a
  · intro a ha
    rw [second_ambient (hu.reg _ hx)]
    exact div_pos (hu.pos _ hx _ ha) (w_pos x)

theorem Cap.capillary (hu : Cap (Real.tan θ) u) (hs : Smooth (Real.tan θ) u)
    (hn : 0 < n) (hθ : Acute θ) :
    CapillarySurface θ (sheet (Real.tan θ) u) (solid (Real.tan θ) u)
      (outerNormal (Real.tan θ) u) where
  compact := by rw [sheet_image]; exact hu.surface_compact.image (ambient n).continuous
  connected := by
    rw [sheet_image]
    exact (hu.surface_connected hθ.tan_pos).image _ (ambient n).continuous.continuousOn
  contact := by
    let : NeZero n := ⟨hn.ne'⟩
    obtain ⟨x,hx⟩ := (NormedSpace.sphere_nonempty (x:=(0:E n))).mpr hθ.tan_pos.le
    exact ⟨_,⟨_,sphere_subset_closedBall hx,rfl⟩,(position_vertical u x).trans
      (height_boundary hu.robin (mem_sphere_zero_iff_norm.mp hx))⟩
  interior := hu.nonempty_interior hn hθ.tan_pos
  upper := fun _ hq => solid_upper hn hθ.tan_pos hu hq
  boundary := solid_frontier hn hθ.tan_pos hu
  unit := fun _ _ => direction_unit _
  outward := by
    rintro _ ⟨x,hx,rfl⟩
    rw [outerNormal,normalIndex_position hu hx]
    have he := ((solid_patch hn hθ.tan_pos hu).exposed hx one_pos).mpr rfl
    rw [one_smul] at he
    exact he
  angle := by
    rintro _ ⟨⟨x,hx,rfl⟩,hh⟩
    have hz : height u x = 0 := (position_vertical u x).symm.trans hh
    have he := (mem_disk.mp hx).eq_or_lt.resolve_right (fun h => (hu.height_pos hn h).ne' hz)
    rw [outerNormal,normalIndex_position hu hx,direction_vertical,inv_w_eq he,
      Real.inv_sqrt_one_add_tan_sq hθ.cos_pos]
  charts := by
    rintro _ ⟨x,hx,rfl⟩
    exact hu.local_chart hs hθ.tan_pos hx

end CapillaryLp

