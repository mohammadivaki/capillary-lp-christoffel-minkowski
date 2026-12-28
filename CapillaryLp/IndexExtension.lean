import Mathlib.Topology.Semicontinuity.Michael
import Mathlib.Analysis.Convex.TotallyBounded
import PaperLib.Dynamics.FixedPoints.LinearizationIndex

/-! # Extension of a compact map with homogeneous boundary values -/
noncomputable section

open Set Metric Filter Topology Dynamics

namespace CapillaryLp.Index

variable {X Y Z : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {U : Set X} {I : Set ℝ} {F : ℝ × X → Y} {A : ℝ × X → X}
    {p q : ℝ} {x x₀ : X}

omit [NormedSpace ℝ X] in
theorem extend_compact [CompleteSpace Y] {f : X → Y} {S : Set X} {B : Y →L[ℝ] Z}
    (hs : IsClosed S) (hne : S.Nonempty) (hf : ContinuousOn f S)
    (hc : IsCompact (closure (f '' S))) (hb : ∀ x ∈ S, B (f x) = 0) :
    ∃ g : X → Y, Continuous g ∧ IsCompact (closure (range g)) ∧ EqOn g f S ∧
      ∀ x, B (g x) = 0 := by
  classical
  let V := closure (convexHull ℝ (f '' S))
  have hk : IsCompact V := isCompact_iff_totallyBounded_isComplete.mpr
    ⟨(hc.totallyBounded.subset subset_closure).convexHull.closure,isClosed_closure.isComplete⟩
  have hv : Convex ℝ V := (convex_convexHull ℝ _).closure
  have hi : MapsTo f S V := fun x hx => subset_closure (subset_convexHull ℝ _ ⟨x,hx,rfl⟩)
  have ht' : f '' S ⊆ (LinearMap.ker B.toLinearMap : Set Y) := by
    rintro _ ⟨x,hx,rfl⟩
    exact hb x hx
  have hz : V ⊆ (LinearMap.ker B.toLinearMap : Set Y) :=
    closure_minimal (convexHull_min ht' (LinearMap.ker B.toLinearMap).convex)
      (isClosed_eq B.continuous continuous_const)
  let W : X → Set Y := fun x => if x ∈ S then {f x} else V
  have hW (x : X) : W x ⊆ V := by
    by_cases h : x ∈ S
    · simpa only [W,ite_eq_left h,singleton_subset_iff] using hi h
    · simp [W,h]
  have hl : LowerHemicontinuous W := by
    rw [lowerHemicontinuous_iff_isOpen_inter_nonempty]
    intro T ht
    apply isOpen_iff_mem_nhds.mpr
    rintro x ⟨y,hy,hy'⟩
    have hym := hW x hy
    by_cases h : x ∈ S
    · simp only [W,ite_eq_left h,mem_singleton_iff] at hy
      subst y
      have hh := mem_nhdsWithin_iff_eventually.mp ((hf x h).preimage_mem_nhdsWithin (ht.mem_nhds hy'))
      filter_upwards [hh] with z h'
      by_cases he : z ∈ S
      · exact ⟨f z,by simp [W,he],h' he⟩
      exact ⟨f x,by simpa only [W,ite_eq_right he] using hym,hy'⟩
    filter_upwards [hs.isOpen_compl.mem_nhds h] with z hz'
    exact ⟨y,by simpa only [W,ite_eq_right (show z ∉ S from hz')] using hym,hy'⟩
  obtain ⟨g,hg,hw⟩ := hl.exists_continuous_selection
    (by intro x; unfold W; split; exact singleton_nonempty _; exact hne.image f |>.mono hi.image_subset)
    (by intro x; unfold W; split; exact convex_singleton _; exact hv)
    (by intro x; unfold W; split; exact isClosed_singleton; exact hk.isClosed)
  have hm (x : X) := hW x (hw x)
  exact ⟨g,hg,hk.of_isClosed_subset isClosed_closure
    (closure_minimal (range_subset_iff.mpr hm) hk.isClosed),
    fun x hx => by simpa only [W,ite_eq_left hx,mem_singleton_iff] using hw x,
    fun x => hz (hm x)⟩

end CapillaryLp.Index
