import CapillaryLp.Supporting

/-! # Orthogonal conjugation after inversion in the sphere -/
noncomputable section

open Set Metric Filter Topology TauCeti.PDE TauCeti.PDE.Capillary
open scoped NNReal RealInnerProductSpace ContDiff

namespace CapillaryLp.EK

variable {n N : ℕ} {R r S ρ h l L B M K J δ γ θ : ℝ} {α : ℝ≥0} {x y z a b : E n}
    {u : E n → ℝ} {A : E n → Mat n} {f g : Fin N → E n → ℝ}

open DiskSpace Matrix
open scoped Matrix.Norms.Elementwise

variable {k : ℕ} {X Y P Q : Mat n} {V W : Set (Mat n)}

def foot (R : ℝ) : E n → E n := glue R id (invPt R)

def reflect (R : ℝ) (A : E n → Mat n) :=
  glue R A (fun x => conjugate (mirror x) (A (invPt R x)))

theorem foot_mem (hR : 0 < R) (x : E n) : foot R x ∈ disk n R := by
  unfold foot glue
  split
  · exact mem_disk.mpr ‹_›
  · exact invPt_mem hR (le_of_not_ge ‹_›)

theorem reflect_md (hR : 0 < R) (k : ℕ) (A T : E n → Mat n) (x : E n) :
    md k (reflect R A x) (reflect R T x) = md k (A (foot R x)) (T (foot R x)) := by
  unfold reflect foot glue
  split
  · rfl
  · have hn := outer_ne hR (show x ∈ DiskSpace.outer n R from le_of_not_ge ‹_›)
    dsimp only
    rw [conjugate_apply,conjugate_apply,md_congr,mirror_det hn,one_mul]

theorem mirror_pd (hx : x ≠ 0) (hp : P.PosDef) : (conjugate (mirror x) P).PosDef := by
  have he : IsUnit (mat (mirror x)) := by
    refine (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr ?_)
    intro eq
    have := mirror_det hx
    simp [eq] at this
  rw [conjugate_apply,← conjTranspose_eq_transpose_of_trivial]
  exact hp.conjTranspose_mul_mul_same (mulVec_injective_of_isUnit he)

theorem reflect_pd (hR : 0 < R) (hp : ∀ x ∈ disk n R, (A x).PosDef) (x : E n) :
    (reflect R A x).PosDef := by
  unfold reflect glue
  split
  · exact hp x (mem_disk.mpr ‹_›)
  · have hx : x ∈ DiskSpace.outer n R := le_of_not_ge ‹_›
    exact mirror_pd (outer_ne hR hx) (hp _ (invPt_mem hR hx))

def conjugates (R : ℝ) (V : Set (Mat n)) :=
  V ∪ (fun z : E n × Mat n => conjugate (mirror z.1) z.2) '' (annulus n R ×ˢ V)

theorem conjugates_compact (hR : 0 < R) (hv : IsCompact V) : IsCompact (conjugates R V) := by
  refine hv.union (((annulus_compact n R).prod hv).image_of_continuousOn ?_)
  intro p hp
  have he : ContDiffAt ℝ 1 (fun z : E n × Mat n => conjugate (mirror z.1) z.2) p :=
    ((conjugate_cd n).contDiffAt.comp p
      ((mirror_cd (outer_ne hR hp.1.2)).comp p contDiffAt_fst)).clm_apply contDiffAt_snd
  exact he.continuousAt.continuousWithinAt

theorem conjugates_pd (hR : 0 < R) (hp : ∀ P ∈ W, P.PosDef) :
    ∀ P ∈ conjugates R W, P.PosDef := by
  rintro P (h|⟨⟨x,Q⟩,⟨hx,hq⟩,rfl⟩)
  · exact hp _ h
  · exact mirror_pd (outer_ne hR hx.2) (hp Q hq)

theorem reflect_mem (hR : 0 < R) (h : ∀ x ∈ disk n R, A x ∈ V)
    (hx : x ∈ disk n (2*R)) : reflect R A x ∈ conjugates R V := by
  unfold reflect glue
  split
  · exact Or.inl (h x (mem_disk.mpr ‹_›))
  · have ho : x ∈ DiskSpace.outer n R := le_of_not_ge ‹_›
    exact Or.inr ⟨(x,A (invPt R x)),⟨⟨hx,ho⟩,h _ (invPt_mem hR ho)⟩,rfl⟩

end CapillaryLp.EK

