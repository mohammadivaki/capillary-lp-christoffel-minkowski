import CapillaryLp.Conjugate
import CapillaryLp.HolderPatch

/-! # Ellipticity and Hölder continuity of the reflected equation -/
noncomputable section

open Set Metric Filter Topology TauCeti
open scoped NNReal RealInnerProductSpace ContDiff

namespace CapillaryLp.DiskSpace

variable {n : ℕ} {R : ℝ} {α β : ℝ≥0} {x y : E n}

open Matrix
open scoped Matrix.Norms.Elementwise

open TauCeti.PDE

structure PrincipalPart (R : ℝ) (α : ℝ≥0) (A : E n → DualMat n) : Prop where
  holder : Holds α A (disk n R)
  pos : ∀ x ∈ disk n R, ∀ b : E n, b ≠ 0 → 0 < A x (CapillaryLp.outer b b)
  rim : ∀ x, ‖x‖ = R → ∀ M, A x (conjugate (mirror x) M) = A x M

def aOut (R : ℝ) (A : E n → DualMat n) (x : E n) :=
  A (invPt R x) ∘L conjugate (mirror x)

def extendA (R : ℝ) (A : E n → DualMat n) := glue R A (aOut R A)

variable {A : E n → DualMat n}

theorem extendA_in : EqOn (extendA R A) A (disk n R) := glue_in

theorem PrincipalPart.extendA_out (h : PrincipalPart R α A) (hR : 0 < R) :
    EqOn (extendA R A) (aOut R A) (outer n R) := by
  refine glue_out fun x hx => ?_
  ext M
  rw [aOut,invPt_rim hR hx]
  exact h.rim _ hx M

theorem PrincipalPart.positive (h : PrincipalPart R α A) (hR : 0 < R) (x b : E n)
    (hb : b ≠ 0) : 0 < extendA R A x (CapillaryLp.outer b b) := by
  rcases le_total ‖x‖ R with hx|hx
  · rw [extendA_in (mem_disk.mpr hx)]
    exact h.pos _ (mem_disk.mpr hx) _ hb
  · have hn := outer_ne hR (show x ∈ outer n R from hx)
    rw [h.extendA_out hR hx,aOut,ContinuousLinearMap.comp_apply,mirror_outer hn]
    exact h.pos _ (invPt_mem hR hx) _ (norm_ne_zero_iff.mp
      ((mirror_norm hn b).trans_ne (norm_ne_zero_iff.mpr hb)))

theorem annulus_inv_lip (n : ℕ) (hR : 0 < R) :
    ∃ K, LipschitzOnWith K (invPt R) (annulus n R) :=
  compact_lipschitz (annulus_compact _ _) fun _ hx => invPt_cd hR (outer_ne hR hx.2)

theorem annulus_maps (n : ℕ) (hR : 0 < R) : MapsTo (invPt R) (annulus n R) (disk n R) :=
  fun _ hx => invPt_mem hR hx.2

theorem PrincipalPart.extended (h : PrincipalPart R α A) (hR : 0 < R)
    (hα : 0 < α) (ha : α ≤ 1) : Holds α (extendA R A) (disk n (2*R)) := by
  obtain ⟨_,hi⟩ := annulus_inv_lip n hR
  have hc : Holds α (fun x => conjugate (mirror x)) (annulus n R) :=
    holds_c1 ha (annulus_compact n R) fun _ hx =>
      (conjugate_cd n).contDiffAt.comp _ (mirror_cd (outer_ne hR hx.2))
  have ho : Holds α (aOut R A) (annulus n R) :=
    ((h.holder.pre hi (annulus_maps n hR)).prod hc).comp
      (g:=fun p : DualMat n × (Mat n →L[ℝ] Mat n) => p.1 ∘L p.2) hα (annulus_compact n R)
      (fun _ _ => contDiffAt_fst.clm_comp contDiffAt_snd)
  obtain ⟨_,h₁⟩ := h.holder.congr (extendA_in (R:=R)).symm
  obtain ⟨_,h₂⟩ := ho.congr ((h.extendA_out hR).symm.mono inter_subset_right)
  exact ⟨_,holder_across hR h₁ h₂⟩

theorem PrincipalPart.uniform (h : PrincipalPart R α A) (hR : 0 < R)
    (hα : 0 < α) (ha : α ≤ 1) :
    ∃ l L, UniformlyEllipticOn (disk n (2 * R)) (fun x => principal n (extendA R A x)) l L := by
  have hc := (disk_compact n _).image_of_continuousOn ((h.extended hR hα ha).cont hα)
  obtain ⟨l,L,hl,hl',hb⟩ := compact_elliptic hc (by
    rintro _ ⟨x,_,rfl⟩
    exact h.positive hR x)
  refine ⟨l,L,hl,hl',fun x hx => ?_⟩
  have he := hb _ (mem_image_of_mem _ hx)
  exact ⟨fun a => by rw [Matrix.toQuadraticForm'_apply]; exact he.1 a,fun a b => he.2 b a⟩

theorem PrincipalPart.entries (h : PrincipalPart R α A) (hR : 0 < R)
    (hα : 0 < α) (ha : α ≤ 1) :
    ∃ K, ∀ i j, HolderOnWith K α (fun x => principal n (extendA R A x) i j) (disk n (2*R)) := by
  obtain ⟨K,hK⟩ := (h.extended hR hα ha).clm (principal n)
  refine ⟨K,fun i j => HolderOnWith.of_dist_le fun x hx y hy => ?_⟩
  refine le_trans ?_ (hK.dist_le hx hy)
  rw [dist_eq_norm,dist_eq_norm]
  exact Matrix.norm_apply_le_norm _ (i:=i) (j:=j)

end CapillaryLp.DiskSpace

