import CapillaryLp.GroundSupport

/-! # The surface normal among all supporting directions -/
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

theorem separating_vector (ha : ‖a‖ = 1) (hd : ‖d‖ = 1) (hne : a ≠ d)
    (hv : ⟪a,vertical n⟫ ≤ ⟪d,vertical n⟫) :
    ∃ b, 0 < ⟪b,vertical n⟫ ∧ 0 < ⟪b,d⟫ ∧ ⟪b,a⟫ < 0 := by
  have hh := (real_inner_le_one_of_norm_eq_one ha hd).lt_of_ne
    (fun h => hne ((inner_eq_one_iff_of_norm_eq_one ha hd).mp h))
  have he : 0 < ⟪d-a,d⟫ := by
    rw [inner_sub_left,real_inner_self_eq_norm_sq,hd,one_pow]
    exact sub_pos.mpr hh
  have hf : ⟪d-a,a⟫ < 0 := by
    rw [inner_sub_left,real_inner_self_eq_norm_sq,ha,one_pow,real_inner_comm a d]
    exact sub_neg.mpr hh
  have ht := along_zero (d-a) (vertical n)
  obtain ⟨t,ht,he,hf⟩ := ((eventually_mem_nhdsWithin (s:=Ioi (0:ℝ))).and
    (((ht.inner tendsto_const_nhds).eventually (lt_mem_nhds he)).and
      ((ht.inner tendsto_const_nhds).eventually (gt_mem_nhds hf)))).exists
  refine ⟨_,?_,he,hf⟩
  rw [inner_add_left,real_inner_smul_left,inner_sub_left,real_inner_self_eq_norm_sq,
    vertical_unit,one_pow,mul_one]
  exact add_pos_of_nonneg_of_pos (sub_nonneg.mpr hv) ht

theorem ground_normal (h : CapillarySurface θ Γ K ν) (hs : d ∈ supportingNormals K q)
    (hq : q ∈ Γ ∩ ground n) (hd : d ∈ directions n θ) : ν q = d := by
  by_contra hn
  obtain ⟨b,hu,ho,hi⟩ := separating_vector (h.unit _ hq.1) hd.1 hn
    ((h.angle _ hq).le.trans hd.2)
  obtain ⟨z,hz⟩ := h.interior
  have hh := supporting_strict (h.unit _ hq.1) (h.outward _ hq.1) hz
  have ht := (h.normal_cont _ hq.1).tendsto
  have hp : ∀ᶠ y in 𝓝[Γ] q, ⟪z-q,ν y⟫ < 0 ∧ ⟪b,ν y⟫ < 0 :=
    ((tendsto_const_nhds.inner ht).eventually (gt_mem_nhds hh)).and
      ((tendsto_const_nhds.inner ht).eventually (gt_mem_nhds hi))
  obtain ⟨t,ht,s,hsc,hy,h₁,h₂⟩ := segment_at_ground h hs hq.2 hz hu ho hp
  let y := (1-s) • (q + t • (z-q)) + s • (q + t • b)
  have he : 0 ≤ ⟪y-q,ν y⟫ := by
    rw [inner_sub_left]
    exact sub_nonneg.mpr ((h.outward _ hy).2 q hs.1)
  have hmem : y - q = (1-s) • (t • (z-q)) + s • (t • b) := by unfold y; module
  rw [hmem,inner_add_left,real_inner_smul_left,real_inner_smul_left,real_inner_smul_left,
    real_inner_smul_left] at he
  change ⟪z-q,ν y⟫ < 0 at h₁
  change ⟪b,ν y⟫ < 0 at h₂
  rcases hsc.1.eq_or_lt with hh|hh
  · rw [← hh,sub_zero,one_mul,zero_mul,add_zero] at he
    exact (mul_neg_of_pos_of_neg ht h₁).not_ge he
  exact (add_neg_of_nonpos_of_neg (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hsc.2)
    (mul_neg_of_pos_of_neg ht h₁).le) (mul_neg_of_pos_of_neg hh
      (mul_neg_of_pos_of_neg ht h₂))).not_ge he

theorem interior_normal (h : CapillarySurface θ Γ K ν)
    (hs : d ∈ supportingNormals K q) (hq : q ∈ Γ)
    (hi : 0 < ⟪q,vertical n⟫) (hd : ‖d‖ = 1) : ν q = d := by
  obtain ⟨C⟩ := h.charts q hq
  have hl : IsLocalMax (fun z => ⟪C.X z,d⟫) C.center := by
    filter_upwards [C.interior_patch hi] with z hz
    simp only [C.base]
    exact hs.2 _ (h.mem hz.1)
  have ht (a) : ⟪fderiv ℝ C.X C.center a,d⟫ = 0 := by
    rw [← fderiv_inner_fixed (C.smoothX.differentiableAt (by simp)),hl.fderiv_eq_zero]
    rfl
  rcases stationary_direction (h.unit _ hq) hd C.inj_X C.tangent ht with he|he
  · exact he
  obtain ⟨z,hz⟩ := h.interior
  have hh := supporting_strict (h.unit _ hq) (h.outward _ hq) hz
  rw [he,inner_neg_right] at hh
  linarith [supporting_strict hd hs hz]

theorem contact (h : CapillarySurface θ Γ K ν) (hθ : Angle θ)
    (hs : d ∈ supportingNormals K q) (hd : ‖d‖ = 1)
    (hf : ⟪q,vertical n⟫ = 0 → Real.cos θ ≤ ⟪d,vertical n⟫) : q ∈ Γ ∧ ν q = d := by
  rcases (show 0 ≤ ⟪q,vertical n⟫ from h.upper hs.1).eq_or_lt with he|he
  · have hm := ground_mem h hθ hs he.symm ⟨hd,hf he.symm⟩
    exact ⟨hm,ground_normal h hs ⟨hm,he.symm⟩ ⟨hd,hf he.symm⟩⟩
  have hh := supporting_frontier hd hs
  rw [h.boundary] at hh
  have hm := hh.resolve_right (fun hs' => he.ne' hs'.2)
  exact ⟨hm,interior_normal h hs hm he hd⟩


end Wide

end CapillaryLp

