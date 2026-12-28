import CapillaryLp.WideSupport

/-! # The cut of the ordinary parallel body, including its bottom face -/
noncomputable section

open Set Metric Filter Topology
open scoped RealInnerProductSpace ContDiff

namespace CapillaryLp

variable {n : ℕ} {R : ℝ} {u v : E n → ℝ} {x y : E n}

variable {S T Ω : Set (E n)} {F G : E n → E n} {f g : E n → ℝ} {θ : ℝ} {k : ℕ}

open MeasureTheory

variable {p : ℝ} {φ s : E n → ℝ} {Γ : Set (E (n+1))} {X : E n → Space n}

variable {K : Solid (n+1)} {q d e₀ : E (n+1)} {ν : E (n+1) → E (n+1)}

variable {Y : E n → E (n+1)}

open scoped Pointwise

variable {r t : ℝ} {W : Set (E (n+1))}

namespace Wide

variable {a b z w₀ : E (n+1)} {c : ℝ} {D : Set (E (n+1))}

open Steiner

theorem horizontal_nonzero (hn : 0 < n) :
    ∃ b : E (n+1), b ≠ 0 ∧ ⟪b,vertical n⟫ = 0 := by
  let a := e (⟨0,hn⟩ : Fin n)
  have he : ‖a‖ = 1 := by simp [a,e,PiLp.norm_single]
  refine ⟨ambient n (a,0),?_,vertical_component _⟩
  intro hh
  have hh' := ambient_norm_sq (a,0)
  rw [hh,norm_zero,he] at hh'
  norm_num at hh'

theorem chord (hc : Convex ℝ D) (hs : 0 ≤ r) (ht : 0 ≤ t)
    (ha : q + r • b ∈ D) (hb : q + t • (-b) ∈ D) : q ∈ D := by
  rcases hs.eq_or_lt with he|hr
  · simpa [← he] using ha
  have hp := add_pos_of_pos_of_nonneg hr ht
  have h₁ : t/(r+t) + r/(r+t) = 1 := by field_simp; ring
  have h₂ : t/(r+t)*r = r/(r+t)*t := by ring
  have h := hc ha hb (div_nonneg ht hp.le) (div_nonneg hr.le hp.le) h₁
  rw [smul_add,smul_add,smul_smul,smul_smul,smul_neg,h₂,add_add_add_comm,
    ← add_smul,h₁,one_smul,add_neg_cancel,add_zero] at h
  exact h

theorem upper_part (hn : 0 < n) (hc : Convex ℝ D)
    {A : Set (E (n+1))} (ha : IsCompact A) (he : frontier A ∩ upperHalf n ⊆ D) :
    A ∩ upperHalf n ⊆ D := by
  rintro q ⟨hq,hv⟩
  obtain ⟨b,hb,hb'⟩ := horizontal_nonzero hn
  obtain ⟨s,hs,hs'⟩ := ray_frontier ha hq hb
  obtain ⟨t,ht,ht'⟩ := ray_frontier ha hq (neg_ne_zero.mpr hb)
  refine chord hc hs ht (b:=b) (he ⟨hs',?_⟩) (he ⟨ht',?_⟩)
  · change 0 ≤ ⟪q+s • b,vertical n⟫
    rw [inner_add_left,real_inner_smul_left,hb',mul_zero,add_zero]
    exact hv
  · change 0 ≤ ⟪q+t • -b,vertical n⟫
    rw [inner_add_left,real_inner_smul_left,inner_neg_left,hb',neg_zero,mul_zero,add_zero]
    exact hv

theorem cut (hn : 0 < n) (h : CapillarySurface θ Γ K ν) (hθ : Angle θ) (ht : 0 < t) :
    (enlarged K θ t : Set (E (n+1))) = shiftedParallel K θ t ∩ upperHalf n := by
  refine Subset.antisymm (subset_inter (enlarged_shift K θ t) (enlarged_upper h ht.le))
    (upper_part hn (enlarged K θ t).convex (shifted_compact _ _ _) ?_)
  rintro q ⟨hq,hm⟩
  obtain ⟨z,hz,rfl⟩ := shifted_contact h hθ ht hq hm
  exact offset_mem h hz _

theorem boundary (hn : 0 < n) (h : CapillarySurface θ Γ K ν) (hθ : Angle θ) (ht : 0 < t) :
    frontier (enlarged K θ t : Set (E (n+1))) =
      capillaryOffset θ ν t '' Γ ∪ ((enlarged K θ t : Set (E (n+1))) ∩ ground n) := by
  ext q
  constructor
  · intro hq
    have hm := (enlarged K θ t).isClosed.frontier_subset hq
    have hu := enlarged_upper h ht.le hm
    rcases (show 0 ≤ ⟪q,vertical n⟫ from hu).eq_or_lt with he|he
    · exact Or.inr ⟨hm,he.symm⟩
    refine Or.inl (shifted_contact h hθ ht ⟨subset_closure (enlarged_shift _ _ _ hm),?_⟩ hu)
    intro hi
    have hv : q ∈ interior (upperHalf n) :=
      mem_interior_iff_mem_nhds.mpr
        ((continuousAt_id.inner continuousAt_const).eventually (le_mem_nhds he))
    apply hq.2
    rw [cut hn h hθ ht,interior_inter]
    exact ⟨hi,hv⟩
  · rintro (⟨z,hz,rfl⟩|⟨hm,hv⟩)
    · exact supporting_frontier (h.unit _ hz) (offset_support h ht.le hz)
    · refine supporting_frontier (show ‖-vertical n‖ = 1 by rw [norm_neg,vertical_unit])
        ⟨hm,fun y hy => ?_⟩
      change ⟪q,vertical n⟫ = 0 at hv
      rw [inner_neg_right,inner_neg_right,neg_le_neg_iff,hv]
      exact enlarged_upper h ht.le hy


end Wide

end CapillaryLp

