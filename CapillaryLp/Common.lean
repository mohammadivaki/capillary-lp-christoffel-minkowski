import CapillaryLp.Schauder

/-! # A family of linear operators with common ellipticity and Hölder bounds -/
noncomputable section

open Set Metric Filter Topology TauCeti
open scoped NNReal RealInnerProductSpace ContDiff

namespace CapillaryLp.DiskSpace

variable {n : ℕ} {R : ℝ} {α β : ℝ≥0} {x y : E n}

open Matrix
open scoped Matrix.Norms.Elementwise

variable {ι : Type} {A : ι → E n → DualMat n} {U : ι → E n → ℝ} {M K : ℝ≥0}

open TauCeti.PDE

structure Common (R : ℝ) (α : ℝ≥0) (A : ι → E n → DualMat n) : Prop where
  holder : Uniform α A (disk n R)
  range : ∃ S : Set (DualMat n), IsCompact S ∧ (∀ i, MapsTo (A i) (disk n R) S) ∧
    ∀ L ∈ S, ∀ b : E n, b ≠ 0 → 0 < L (CapillaryLp.outer b b)
  rim : ∀ i x, ‖x‖ = R → ∀ M, A i x (conjugate (mirror x) M) = A i x M

theorem Common.part (h : Common R α A) (i : ι) : PrincipalPart R α (A i) := by
  obtain ⟨_,hk⟩ := h.holder.holder
  obtain ⟨_,_,hm,hp⟩ := h.range
  exact ⟨⟨_,hk i⟩,fun _ hx => hp _ (hm i hx),h.rim i⟩

theorem Common.elliptic (h : Common R α A) (hR : 0 < R) :
    ∃ l L, ∀ i, UniformlyEllipticOn (disk n (2*R))
      (fun x => principal n (extendA R (A i) x)) l L := by
  obtain ⟨V,hv,hm,hp⟩ := h.range
  let F (z : E n × DualMat n) := z.2 ∘L conjugate (mirror z.1)
  let W := V ∪ F '' (annulus n R ×ˢ V)
  have hc : IsCompact W := by
    refine hv.union (((annulus_compact n R).prod hv).image_of_continuousOn ?_)
    intro p hp'
    have hh : ContDiffAt ℝ 1 F p := contDiffAt_snd.clm_comp
      ((conjugate_cd n).contDiffAt.comp p
        ((mirror_cd (outer_ne hR hp'.1.2)).comp p contDiffAt_fst))
    exact hh.continuousAt.continuousWithinAt
  have he : ∀ L ∈ W, ∀ b : E n, b ≠ 0 → 0 < L (CapillaryLp.outer b b) := by
    rintro L (hl|⟨⟨x,B⟩,⟨hx,hb⟩,rfl⟩)
    · exact hp _ hl
    intro b hne
    have hn := outer_ne hR hx.2
    change 0 < B (conjugate (mirror x) (CapillaryLp.outer b b))
    rw [mirror_outer hn]
    exact hp _ hb _ (norm_ne_zero_iff.mp ((mirror_norm hn b).trans_ne (norm_ne_zero_iff.mpr hne)))
  obtain ⟨l,L,hl,hL,hb⟩ := compact_elliptic hc he
  refine ⟨l,L,fun i => ⟨hl,hL,fun x hx => ?_⟩⟩
  have hw : extendA R (A i) x ∈ W := by
    rcases le_total ‖x‖ R with hy|hy
    · rw [extendA_in (mem_disk.mpr hy)]
      exact Or.inl (hm i (mem_disk.mpr hy))
    rw [(h.part i).extendA_out hR hy]
    exact Or.inr ⟨(x,A i (invPt R x)),⟨⟨hx,hy⟩,hm i (invPt_mem hR hy)⟩,rfl⟩
  have hg := hb _ hw
  exact ⟨fun a => by rw [toQuadraticForm'_apply]; exact hg.1 a,fun a b => hg.2 b a⟩

theorem Uniform.across {Y : Type} [NormedAddCommGroup Y] {f : ι → E n → Y}
    (hi : Uniform α f (disk n R)) (ho : Uniform α f (annulus n R)) (hR : 0 < R) :
    Uniform α f (disk n (2*R)) := by
  obtain ⟨K,M,hk⟩ := hi
  obtain ⟨L,N,hl⟩ := ho
  refine ⟨K+L,max M N,fun i => ⟨holder_across hR (hk i).1 (hl i).1,fun x hx => ?_⟩⟩
  rw [NNReal.coe_max]
  rcases le_total ‖x‖ R with hy|hy
  · exact le_max_of_le_left ((hk i).2 x (mem_disk.mpr hy))
  exact le_max_of_le_right ((hl i).2 x ⟨hx,hy⟩)

theorem Uniform.compL {X Y Z : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    [FiniteDimensional ℝ X] [FiniteDimensional ℝ Y] [FiniteDimensional ℝ Z]
    {F : ι → E n → Y →L[ℝ] Z} {G : ι → E n → X →L[ℝ] Y} {s : Set (E n)}
    (hf : Uniform α F s) (hg : Uniform α G s) :
    Uniform α (fun i x => F i x ∘L G i x) s := by
  let _ := FiniteDimensional.proper ℝ ((Y →L[ℝ] Z) × (X →L[ℝ] Y))
  exact (hf.prod hg).post (F:=fun p => p.1 ∘L p.2) (contDiff_fst.clm_comp contDiff_snd)

theorem Uniform.evalL {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ X] [FiniteDimensional ℝ Y]
    {F : ι → E n → X →L[ℝ] Y} {s : Set (E n)} (hf : Uniform α F s) (b : X) :
    Uniform α (fun i x => F i x b) s := by
  let _ := FiniteDimensional.proper ℝ (X →L[ℝ] Y)
  exact hf.post (F:=fun L => L b) (contDiff_id.clm_apply contDiff_const)

theorem Common.out (h : Common R α A) (hR : 0 < R) (hα : 0 < α) (ha : α ≤ 1) :
    Uniform α (fun i => extendA R (A i)) (disk n (2*R)) := by
  have hc : Holds α (fun x => conjugate (mirror x)) (annulus n R) :=
    holds_c1 ha (annulus_compact n R) fun _ hx =>
      (conjugate_cd n).contDiffAt.comp _ (mirror_cd (outer_ne hR hx.2))
  have ho : Uniform α (fun i => aOut R (A i)) (annulus n R) :=
    Uniform.compL (X:=Mat n) (Y:=Mat n) (Z:=ℝ) (h.holder.pre_inv hR)
      (hc.uniform hα (annulus_compact n R))
  exact (h.holder.congr (f':=fun i => extendA R (A i)) (fun _ => extendA_in.symm)).across
    (ho.congr (fun i => ((h.part i).extendA_out hR).symm.mono inter_subset_right)) hR

end CapillaryLp.DiskSpace

