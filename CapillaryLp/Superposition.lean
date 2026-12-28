import CapillaryLp.Bundle
import TauCeti.Analysis.Holder.Postcomposition
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-! # Smooth maps between Hölder spaces

The cutoff argument follows the companion formalization
`PrescribedLp/Composition.lean`. The pointwise map need only be smooth
in a neighborhood of the image of the given argument.
-/
noncomputable section

open Set Metric Filter Topology TauCeti
open scoped NNReal RealInnerProductSpace ContDiff

namespace CapillaryLp.DiskSpace

variable {n : ℕ} {R : ℝ} {α β : ℝ≥0} {x y : E n}

variable {X Y Z : Type} [MetricSpace X] [CompactSpace X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z]

open Classical in
def post (G : Y → Z) (f : HolderSpace α X Y) : HolderSpace α X Z :=
  if h : ∃ g : HolderSpace α X Z, ∀ x, g x = G (f x) then h.choose else 0

omit [CompactSpace X] [FiniteDimensional ℝ Y] in
theorem post_eq {G : Y → Z} {f : HolderSpace α X Y} {g : HolderSpace α X Z}
    (h : ∀ x, g x = G (f x)) : post G f = g := by
  have he : ∃ g : HolderSpace α X Z, ∀ x, g x = G (f x) := ⟨g,h⟩
  rw [post,dite_eq_left he]
  exact HolderSpace.ext fun x => (he.choose_spec x).trans (h x).symm

def SmoothNear (G : Y → Z) (y : Y) := ∀ᶠ z in 𝓝 y, ContDiffAt ℝ ∞ G z

theorem smooth_cutoff {K : Set Y} (hK : IsCompact K) {G : Y → Z}
    (hG : ∀ y ∈ K, SmoothNear G y) :
    ∃ (F : Y → Z) (δ : ℝ), 0 < δ ∧ ContDiff ℝ ∞ F ∧ HasCompactSupport F ∧
      EqOn F G (thickening δ K) := by
  let U := interior {y | ContDiffAt ℝ ∞ G y}
  have hi : K ⊆ U := fun _ hy => mem_interior_iff_mem_nhds.mpr (hG _ hy)
  obtain ⟨r,hr,hsub⟩ := hK.exists_cthickening_subset_open isOpen_interior hi
  obtain ⟨χ,hχ,_,hs,ho⟩ := exists_contDiff_support_eq_eq_one_iff (n:=⊤)
    isOpen_thickening isClosed_cthickening
    (cthickening_subset_thickening' hr (half_lt_self hr) K)
  let F (z : Y) := χ z • G z
  have hz (z : Y) (hz : z ∉ cthickening r K) : F z = 0 := by
    have hh : χ z = 0 := by
      by_contra hn
      exact hz (thickening_subset_cthickening _ _ (by rw [← hs]; exact hn))
    simp [F,hh]
  refine ⟨F,r/2,half_pos hr,contDiff_iff_contDiffAt.mpr ?_,?_,?_⟩
  · intro y
    by_cases hy : y ∈ cthickening r K
    · exact hχ.contDiffAt.smul (show ContDiffAt ℝ ∞ G y from interior_subset (hsub hy))
    · exact (contDiffAt_const (c:=(0:Z))).congr_of_eventuallyEq
        ((isClosed_cthickening.isOpen_compl.eventually_mem hy).mono fun z h => hz z h)
  · apply (hK.cthickening (r:=r)).of_isClosed_subset (isClosed_tsupport _)
    exact closure_minimal (fun y hy => Classical.byContradiction fun h => hy (hz y h)) isClosed_cthickening
  · intro y hy
    simp [F,(ho y).mp (thickening_subset_cthickening _ _ hy)]

omit [CompactSpace X] in
theorem post_on {G : Y → Z} {f : HolderSpace α X Y} {K : Set Y} (hK : IsCompact K)
    (hr : ∀ x, f x ∈ K) (h : ∀ y ∈ K, SmoothNear G y) :
    ContDiffAt ℝ ∞ (post (α:=α) (X:=X) G) f ∧
      ∀ᶠ g in 𝓝 f, ∀ x, post G g x = G (g x) := by
  obtain ⟨F,δ,hδ,hd,hc,he⟩ := smooth_cutoff hK h
  obtain ⟨C,hC⟩ := (hc.fderiv ℝ).exists_bound_of_continuous (hd.continuous_fderiv (by simp))
  have hl : LipschitzWith C.toNNReal F :=
    lipschitzWith_of_nnNorm_fderiv_le (hd.differentiable (by simp)) fun x =>
      NNReal.coe_le_coe.mp ((hC x).trans (Real.le_coe_toNNReal _))
  have hd' := HolderSpace.contDiff_infty_compLeft (α:=α) (X:=X) hl hd fun i _ =>
    (hc.iteratedFDeriv (𝕜:=ℝ) i).exists_bound_of_continuous
      (hd.continuous_iteratedFDeriv (by exact_mod_cast (show (i:ℕ∞) ≤ ⊤ from le_top)))
  have ht : ∀ᶠ g in 𝓝 f, ∀ x, HolderSpace.compLeft F hl g x = G (g x) := by
    filter_upwards [ball_mem_nhds f hδ] with g hg
    intro x
    apply he
    refine mem_thickening_iff.mpr ⟨f x,hr x,?_⟩
    rw [dist_eq_norm]
    exact ((g-f).norm_apply_le x).trans_lt (by rwa [← dist_eq_norm])
  have heq : post (α:=α) (X:=X) G =ᶠ[𝓝 f] HolderSpace.compLeft F hl :=
    ht.mono fun _ hg => post_eq hg
  exact ⟨hd'.contDiffAt.congr_of_eventuallyEq heq,
    (heq.and ht).mono fun _ h => by rw [h.1]; exact h.2⟩

theorem post_smooth {G : Y → Z} {f : HolderSpace α X Y} (h : ∀ x, SmoothNear G (f x)) :
    ContDiffAt ℝ ∞ (post (α:=α) (X:=X) G) f ∧
      ∀ᶠ g in 𝓝 f, ∀ x, post G g x = G (g x) :=
  post_on (isCompact_range f.continuous) (fun x => mem_range_self x)
    (by rintro _ ⟨x,rfl⟩; exact h x)

end CapillaryLp.DiskSpace

