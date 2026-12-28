import CapillaryLp.AngleRange

/-! # Supporting hyperplanes at the boundary of the half-space -/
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

theorem along_zero (q b : E (n+1)) :
    Tendsto (fun t : ℝ => q + t • b) (𝓝[>] 0) (𝓝 q) := by
  simpa using (line_deriv q b 0).continuousAt.continuousWithinAt (s:=Ioi 0) |>.tendsto

theorem segment_at_ground (h : CapillarySurface θ Γ K ν) (hs : d ∈ supportingNormals K q)
    (hq : ⟪q,vertical n⟫ = 0) (hz : z ∈ interior (K : Set (E (n+1))))
    (hu : 0 < ⟪b,vertical n⟫) (ho : 0 < ⟪b,d⟫)
    {P : E (n+1) → Prop} (hp : ∀ᶠ y in 𝓝[Γ] q, P y) :
    ∃ t : ℝ, 0 < t ∧ ∃ s ∈ Icc (0:ℝ) 1,
      let y := (1-s) • (q + t • (z-q)) + s • (q + t • b)
      y ∈ Γ ∧ P y := by
  rw [eventually_nhdsWithin_iff] at hp
  obtain ⟨r,hr,hB⟩ := Metric.mem_nhds_iff.mp hp
  have ha := (along_zero q (z-q)).eventually (eventually_mem_set.mpr (ball_mem_nhds q hr))
  have hb := (along_zero q b).eventually (eventually_mem_set.mpr (ball_mem_nhds q hr))
  obtain ⟨t,ht,ht',ha,hb⟩ := ((eventually_mem_nhdsWithin (s:=Ioi (0:ℝ))).and
    (((eventually_lt_nhds (zero_lt_one : (0:ℝ) < 1)).filter_mono nhdsWithin_le_nhds).and
      (ha.and hb))).exists
  change 0 < t at ht
  have hi := K.convex.add_smul_sub_mem hs.1 (interior_subset hz) ⟨ht.le,ht'.le⟩
  have he : q + t • b ∉ K := by
    intro he
    have hh := hs.2 _ he
    rw [inner_add_left,real_inner_smul_left,add_le_iff_nonpos_right] at hh
    exact (mul_pos ht ho).not_ge hh
  obtain ⟨s,hsc,hf⟩ := segment_frontier hi he
  have h₁ : 0 < ⟪q+t • (z-q),vertical n⟫ := by
    rw [inner_add_left,real_inner_smul_left,inner_sub_left,hq,zero_add,sub_zero]
    exact mul_pos ht (h.inside_above hz)
  have h₂ : 0 < ⟪q+t • b,vertical n⟫ := by
    rw [inner_add_left,real_inner_smul_left,hq,zero_add]
    exact mul_pos ht hu
  rw [h.boundary] at hf
  have hx := hf.resolve_right (by
    rintro ⟨_,hv⟩
    change ⟪(1-s) • (q + t • (z-q)) + s • (q + t • b),vertical n⟫ = 0 at hv
    rw [inner_add_left,real_inner_smul_left,real_inner_smul_left] at hv
    rcases hsc.1.eq_or_lt with hh|hh
    · rw [← hh,sub_zero,one_mul,zero_mul,add_zero] at hv
      exact h₁.ne' hv
    · exact (add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr hsc.2) h₁.le)
        (mul_pos hh h₂)).ne' hv)
  exact ⟨t,ht,s,hsc,hx,hB ((convex_ball q r) ha hb (sub_nonneg.mpr hsc.2) hsc.1
    (sub_add_cancel _ _)) hx⟩

theorem ground_mem (h : CapillarySurface θ Γ K ν) (hθ : Angle θ)
    (hs : d ∈ supportingNormals K q) (hq : ⟪q,vertical n⟫ = 0) (hd : d ∈ directions n θ) :
    q ∈ Γ := by
  by_contra hn
  obtain ⟨z,hz⟩ := h.interior
  have hh := hθ.lower.trans_le hd.2
  have hu : 0 < ⟪d + vertical n,vertical n⟫ := by
    rw [inner_add_left,real_inner_self_eq_norm_sq,vertical_unit]
    linarith
  have ho : 0 < ⟪d + vertical n,d⟫ := by
    rw [inner_add_left,real_inner_self_eq_norm_sq,hd.1,real_inner_comm d]
    linarith
  have hp := (h.compact.isClosed.isOpen_compl.eventually_mem hn).filter_mono
    (nhdsWithin_le_nhds (s:=Γ))
  obtain ⟨_,_,_,_,hy,hy'⟩ := segment_at_ground h hs hq hz hu ho hp
  exact hy' hy


end Wide

end CapillaryLp

