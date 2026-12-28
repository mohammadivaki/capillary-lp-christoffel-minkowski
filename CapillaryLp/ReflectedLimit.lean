import CapillaryLp.GroundReflection
import CapillaryLp.NormalDirections
import PaperLib.Geometry.Convex.Blaschke

/-! # Selection and dimension of the limiting reflected body -/
noncomputable section

open Set Metric Filter Topology
open scoped RealInnerProductSpace ContDiff

namespace CapillaryLp

variable {n : ℕ} {R : ℝ} {u v : E n → ℝ} {x y : E n}

variable {S T Ω : Set (E n)} {F G : E n → E n} {f g : E n → ℝ} {θ : ℝ} {k : ℕ}

open MeasureTheory Steiner
open scoped Pointwise

namespace Double

variable {K : Solid (n+1)} {z w₀ : Space n} {q : E (n+1)} {a b c M p : ℝ}

theorem patch_support (h : Patch K R u) (hx : x ∈ disk n R) :
    K.innerSupportFun (direction x) = support u x := by
  obtain ⟨q,hq,he⟩ := K.exists_mem_inner_eq_innerSupportFun (direction x)
  obtain ⟨z,rfl⟩ := (ambient n).surjective q
  refine le_antisymm ?_ ?_
  · rw [← he,inner_direction]
    exact div_le_div_of_nonneg_right (h.le z hq x hx) (w_pos x).le
  · have hh := ConvexBody.inner_le_innerSupportFun (direction x) (h.mem x hx)
    rwa [inner_direction,plane_point_self] at hh

theorem slab (hn : 0 < n) (hR : 0 < R) (hu : Cap R u)
    (hq : q ∈ reflected (solid R u)) : |⟪q,vertical n⟫| ≤ u 0 := by
  obtain ⟨z,rfl⟩ := (ambient n).surjective q
  rw [vertical_component]
  simpa using (mem_reflected hn hR hu).mp hq 0 (zero_mem_disk n hR.le)

theorem radius (hn : 0 < n) (hR : 0 < R) (hu : Cap R u)
    (ha : ∀ x ∈ disk n R, u x ≤ M) (hq : q ∈ reflected (solid R u)) :
    ‖q‖ ≤ M/R + M := by
  have hh := (slab hn hR hu hq).trans (ha 0 (zero_mem_disk n hR.le))
  obtain ⟨z,rfl⟩ := (ambient n).surjective q
  rw [vertical_component] at hh
  have he : ‖z.1‖ ≤ M/R := by
    refine (le_div_iff₀ hR).mpr (dual_estimate hR _ ?_)
    intro x hx
    exact (le_add_of_nonneg_right (abs_nonneg z.2)).trans
      (((mem_reflected hn hR hu).mp hq x hx).trans (ha x hx))
  refine le_trans (b := ‖z.1‖ + |z.2|) ?_ (add_le_add he hh)
  apply le_of_sq_le_sq _ (by positivity)
  rw [ambient_norm_sq]
  nlinarith [sq_abs z.2, mul_nonneg (norm_nonneg z.1) (abs_nonneg z.2)]

def sequence (R : ℝ) (U : ℕ → E n → ℝ) (i : ℕ) := reflected (solid R (U i))

variable {U : ℕ → E n → ℝ}

theorem selection (hn : 0 < n) (hR : 0 < R) (hM : 0 ≤ M)
    (hu : ∀ i, Cap R (U i)) (ha : ∀ i, ∀ x ∈ disk n R, U i x ≤ M) :
    ∃ (K : Solid (n+1)) (φ : ℕ → ℕ), StrictMono φ ∧
      Tendsto (sequence R (U ∘ φ)) atTop (𝓝 K) :=
  ConvexBody.blaschke_selection (K:=sequence R U) (R:=M/R+M) (by positivity)
    (fun i _ h => radius hn hR (hu i) (ha i) h)

theorem horizontal (hn : 0 < n) (hR : 0 < R) (hu : ∀ i, Cap R (U i))
    (hA : Tendsto (sequence R U) atTop (𝓝 K))
    (hH : Tendsto (fun i => U i 0) atTop (𝓝 0)) :
    vertical n ∈ (Submodule.span ℝ (K : Set (E (n+1))))ᗮ := by
  rw [Submodule.mem_orthogonal']
  suffices hh : Submodule.span ℝ (K : Set (E (n+1))) ≤ (innerSL ℝ (vertical n)).ker from
    fun _ h => hh h
  apply Submodule.span_le.mpr
  intro q hq
  change ⟪vertical n,q⟫ = 0
  rw [real_inner_comm]
  have hh : Tendsto (fun i => foot (sequence R U i) q) atTop (𝓝 q) := by
    have hg := tendsto_const_nhds (x:=q) |>.sub (gap_tendsto hA q)
    rw [gap_eq_zero.mpr hq,sub_zero] at hg
    simpa [gap] using hg
  have ht := squeeze_zero (fun i => abs_nonneg ⟪foot (sequence R U i) q,vertical n⟫)
    (fun i => slab hn hR (hu i) (foot_mem _ _)) hH
  exact abs_eq_zero.mp (tendsto_nhds_unique (hh.inner tendsto_const_nhds).abs ht)

theorem span_ne_bot (hn : 0 < n) (hR : 0 < R) (hu : ∀ i, Cap R (U i))
    (hA : Tendsto (sequence R U) atTop (𝓝 K)) (ha : 0 < a)
    (hb : ∀ i, ∃ x ∈ disk n R, a ≤ support (U i) x) :
    Submodule.span ℝ (K : Set (E (n+1))) ≠ ⊥ := by
  intro hl
  obtain ⟨i,hi⟩ := (hA.eventually (ball_mem_nhds K ha)).exists
  obtain ⟨x,hx,hb⟩ := hb i
  have hh := (abs_le.mp ((sequence R U i).abs_innerSupportFun_sub_le_dist K
    (direction_unit x).le)).2
  obtain ⟨q,hq,he⟩ := K.exists_mem_inner_eq_innerSupportFun (direction x)
  have hz : q ∈ Submodule.span ℝ (K : Set (E (n+1))) := Submodule.subset_span hq
  rw [hl,Submodule.mem_bot] at hz
  rw [← he,hz,inner_zero_left,sub_zero,sequence,patch_support (reflected_patch hn hR (hu i)) hx] at hh
  exact (not_le_of_gt (mem_ball.mp hi)) (hb.trans hh)


end Double

end CapillaryLp

