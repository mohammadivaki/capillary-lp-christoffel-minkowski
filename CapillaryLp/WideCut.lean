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

/-- The body Lₜ in Steps 4–6 is the intersection of Kₜ with the upper half-space. -/
def cutBody (h : CapillarySurface θ Γ K ν) (t : ℝ) : Solid (n+1) :=
  ⟨shiftedParallel K θ t ∩ upperHalf n,
    (shifted_convex K θ t).inter (half_convex n),
    (shifted_compact K θ t).inter_right (half_closed n),
    K.nonempty.mono fun _ hx => ⟨enlarged_shift K θ t (enlarged_subset K θ t hx),h.upper hx⟩⟩

theorem mem_cutBody (h : CapillarySurface θ Γ K ν) :
    q ∈ cutBody h t ↔ q ∈ shiftedParallel K θ t ∧ q ∈ upperHalf n := Iff.rfl

theorem subset_cutBody (h : CapillarySurface θ Γ K ν) (t : ℝ) :
    (K : Set (E (n+1))) ⊆ cutBody h t :=
  fun _ hx => ⟨enlarged_shift K θ t (enlarged_subset K θ t hx),h.upper hx⟩

/-- Step 4. The tangent plane at φₜ(x) supports the whole ordinary parallel body Kₜ. -/
theorem offset_shifted_support (h : CapillarySurface θ Γ K ν) (ht : 0 ≤ t) (hq : q ∈ Γ) :
    capillaryOffset θ ν t q ∈ shiftedParallel K θ t ∧
    ∀ w ∈ shiftedParallel K θ t, ⟪w,ν q⟫ ≤ ⟪capillaryOffset θ ν t q,ν q⟫ := by
  refine ⟨enlarged_shift _ _ _ (offset_mem h hq t),?_⟩
  rintro _ ⟨_,⟨a,ha,rfl⟩,_,⟨b,hb,rfl⟩,rfl⟩
  have hb' := real_inner_le_norm b (ν q)
  rw [h.unit _ hq,mul_one] at hb'
  rw [mem_closedBall,dist_zero_right] at hb
  have hn := mul_le_mul_of_nonneg_left (hb'.trans hb) ht
  have hs := (h.outward _ hq).2 a ha
  simp only [capillaryOffset,translatedNormal,inner_add_left,inner_sub_left,
    real_inner_smul_left,real_inner_self_eq_norm_sq,h.unit _ hq,one_pow]
  linarith only [hn,hs]

theorem offset_cut_support (h : CapillarySurface θ Γ K ν) (ht : 0 ≤ t) (hq : q ∈ Γ) :
    ν q ∈ supportingNormals (cutBody h t) (capillaryOffset θ ν t q) := by
  obtain ⟨hm,hs⟩ := offset_shifted_support h ht hq
  exact ⟨⟨hm,enlarged_upper h ht (offset_mem h hq t)⟩,fun _ hy => hs _ hy.1⟩

/-- Off the ground, the boundary of Lₜ agrees with the offset of the interior of Σ. -/
theorem cut_above (h : CapillarySurface θ Γ K ν) (hθ : Angle θ) (ht : 0 < t) :
    frontier (cutBody h t : Set (E (n+1))) \ ground n =
      capillaryOffset θ ν t '' (Γ \ ground n) := by
  ext y
  constructor
  · rintro ⟨hf,hy⟩
    have hm := (mem_cutBody h).mp ((cutBody h t).isClosed.frontier_subset hf)
    have hp : 0 < ⟪y,vertical n⟫ := lt_of_le_of_ne hm.2 (fun he => hy he.symm)
    have hf' : y ∈ frontier (shiftedParallel K θ t) := by
      refine ⟨subset_closure hm.1,fun hi => hf.2 ?_⟩
      change y ∈ interior (shiftedParallel K θ t ∩ upperHalf n)
      rw [interior_inter]
      exact ⟨hi,mem_interior_iff_mem_nhds.mpr
        ((continuousAt_id.inner continuousAt_const).eventually (le_mem_nhds hp))⟩
    obtain ⟨x,hx,rfl⟩ := shifted_contact_above h hθ ht hf' hp
    exact ⟨x,⟨hx,fun hx' => hy ((offset_ground h ht.le hx).mpr hx')⟩,rfl⟩
  · rintro ⟨x,⟨hx,hx'⟩,rfl⟩
    exact ⟨supporting_frontier (h.unit _ hx) (offset_cut_support h ht.le hx),
      fun hy => hx' ((offset_ground h ht.le hx).mp hy)⟩

/-- A point above the ground satisfying the support inequalities on the cap lies
in the body whenever the rim directions have support points on the ground. -/
theorem mem_of_cap_support {n : ℕ} {θ : ℝ} {D : Solid (n+1)} {y : E (n+1)}
    (hθ : Angle θ) (hy : y ∈ upperHalf n) (hg : ∃ z ∈ D, z ∈ ground n)
    (hmax : ∀ d ∈ directions n θ, ∃ z ∈ D, ⟪y,d⟫ ≤ ⟪z,d⟫ ∧
      (⟪d,vertical n⟫ = Real.cos θ → z ∈ ground n)) : y ∈ D := by
  by_contra hout
  obtain ⟨f,c,hf,hc⟩ := geometric_hahn_banach_closed_point D.convex D.isClosed hout
  let a := (InnerProductSpace.toDual ℝ (E (n+1))).symm f
  have ha (z : E (n+1)) : ⟪z,a⟫ = f z := by
    rw [real_inner_comm,InnerProductSpace.toDual_symm_apply]
  have hsep (z : E (n+1)) (hz : z ∈ D) : ⟪z,a⟫ < ⟪y,a⟫ := by
    rw [ha,ha]
    exact (hf z hz).trans hc
  have hne : a ≠ 0 := by
    obtain ⟨z,hz,_⟩ := hg
    have hh := hsep z hz
    intro he
    rw [he,inner_zero_right,inner_zero_right] at hh
    exact (lt_irrefl _) hh
  let d := unit a
  have hd : ‖d‖ = 1 := norm_unit hne
  have hstrict (z : E (n+1)) (hz : z ∈ D) : ⟪z,d⟫ < ⟪y,d⟫ := by
    rw [show d = ‖a‖⁻¹ • a from rfl,real_inner_smul_right,real_inner_smul_right]
    exact mul_lt_mul_of_pos_left (hsep z hz) (inv_pos.mpr (norm_pos_iff.mpr hne))
  have hlow : ⟪d,vertical n⟫ < Real.cos θ := by
    by_contra! hle
    obtain ⟨z,hz,hh,_⟩ := hmax d ⟨hd,hle⟩
    exact (hstrict z hz).not_ge hh
  -- Interpolate between the separating direction and the vertical.
  let v : ℝ → E (n+1) := fun s => (1-s) • d + s • vertical n
  let g : ℝ → ℝ := fun s => ⟪v s,vertical n⟫ - Real.cos θ * ‖v s‖
  have hcont : Continuous g := by unfold g v; fun_prop
  have h₀ : g 0 < 0 := by simpa [g,v,hd] using sub_neg.mpr hlow
  have h₁ : 0 < g 1 := by
    simpa [g,v,real_inner_self_eq_norm_sq,vertical_unit] using sub_pos.mpr hθ.upper
  obtain ⟨s,hs,hs'⟩ := intermediate_value_Icc zero_le_one hcont.continuousOn
    (show (0:ℝ) ∈ Icc (g 0) (g 1) from ⟨h₀.le,h₁.le⟩)
  have hs₁ : s < 1 := hs.2.lt_of_ne (by rintro rfl; exact h₁.ne hs'.symm)
  have htest (z : E (n+1)) (hz : z ∈ D) (hz₀ : z ∈ ground n) :
      ⟪z,v s⟫ < ⟪y,v s⟫ := by
    change ⟪z,vertical n⟫ = 0 at hz₀
    simp only [v,inner_add_right,real_inner_smul_right,hz₀,mul_zero,add_zero]
    exact lt_of_lt_of_le (mul_lt_mul_of_pos_left (hstrict z hz) (sub_pos.mpr hs₁))
      (le_add_of_nonneg_right (mul_nonneg hs.1 hy))
  by_cases hv : v s = 0
  · obtain ⟨z,hz,hz₀⟩ := hg
    have hh := htest z hz hz₀
    simp [hv] at hh
  have hrim : ⟪unit (v s),vertical n⟫ = Real.cos θ := by
    have he : ⟪v s,vertical n⟫ = Real.cos θ * ‖v s‖ := sub_eq_zero.mp hs'
    rw [unit,real_inner_smul_left,he,mul_comm (Real.cos θ),
      inv_mul_cancel_left₀ (norm_ne_zero_iff.mpr hv)]
  obtain ⟨z,hz,hh,hz₀⟩ := hmax (unit (v s)) ⟨norm_unit hv,hrim.ge⟩
  rw [unit,real_inner_smul_right,real_inner_smul_right] at hh
  exact (mul_lt_mul_of_pos_left (htest z hz (hz₀ hrim))
    (inv_pos.mpr (norm_pos_iff.mpr hv))).not_ge hh

end Wide

end CapillaryLp

