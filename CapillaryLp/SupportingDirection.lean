import CapillaryLp.SphericalRegion

/-! # A supporting direction in the spherical cap is the outer normal -/
noncomputable section

open Set Metric Filter Topology
open scoped RealInnerProductSpace ContDiff

namespace CapillaryLp

variable {n : ℕ} {R : ℝ} {u v : E n → ℝ} {x y : E n}

variable {S T Ω : Set (E n)} {F G : E n → E n} {f g : E n → ℝ} {θ : ℝ} {k : ℕ}

open MeasureTheory

variable {p : ℝ} {φ s : E n → ℝ} {Γ : Set (E (n+1))} {X : E n → Space n}

variable {K : Solid (n+1)} {q d e₀ : E (n+1)} {ν : E (n+1) → E (n+1)}

theorem rise_along {F : E n → E (n+1)} (hc : DifferentiableAt ℝ F x) {a : E n}
    (hp : 0 < ⟪fderiv ℝ F x a,d⟫) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, ⟪F x,d⟫ < ⟪F (x + t • a),d⟫ := by
  have hd := fderiv_line (f:=fun z => ⟪F z,d⟫) (hc.inner ℝ (differentiableAt_const d)) a
  rw [fderiv_inner_fixed hc] at hd
  filter_upwards [(hd.tendsto_slope.mono_left (nhdsGT_le_nhdsNE 0)).eventually
    (lt_mem_nhds hp),self_mem_nhdsWithin] with t ht ht'
  change 0 < t at ht'
  change 0 < slope (fun t : ℝ => ⟪F (x+t • a),d⟫) 0 t at ht
  rw [slope_def_field,sub_zero,zero_smul,add_zero] at ht
  exact sub_pos.mp ((div_pos_iff_of_pos_right ht').mp ht)

theorem angle_lt_one (hθ : Acute θ) : Real.cos θ < 1 := by
  have hh := Real.sin_pos_of_pos_of_lt_pi hθ.1 (by linarith [Real.pi_pos,hθ.2])
  nlinarith [Real.sin_sq_add_cos_sq θ,Real.cos_le_one θ]

namespace CapillarySurface

theorem interior_normal (h : CapillarySurface θ Γ K ν) (hq : q ∈ Γ)
    (hi : 0 < ⟪q,vertical n⟫) (hd : ‖d‖ = 1) (hv : 0 < ⟪d,vertical n⟫)
    (hm : ∀ p ∈ Γ, ⟪p,d⟫ ≤ ⟪q,d⟫) (hν : 0 < ⟪ν q,vertical n⟫) : ν q = d := by
  obtain ⟨C⟩ := h.charts q hq
  have hl : IsLocalMax (fun z => ⟪C.X z,d⟫) C.center := by
    filter_upwards [C.interior_patch hi] with z hz
    simp only [C.base]
    exact hm _ hz.1
  have ht (a) : ⟪fderiv ℝ C.X C.center a,d⟫ = 0 := by
    rw [← fderiv_inner_fixed (C.smoothX.differentiableAt (by simp)),hl.fderiv_eq_zero]
    rfl
  rcases stationary_direction (h.unit _ hq) hd C.inj_X C.tangent ht with he|he
  · exact he
  rw [he,inner_neg_left] at hν
  linarith

theorem boundary_normal (h : CapillarySurface θ Γ K ν) (hθ : Acute θ)
    (hq : q ∈ Γ ∩ ground n) (hd : ‖d‖ = 1) (hv : Real.cos θ ≤ ⟪d,vertical n⟫)
    (hm : ∀ p ∈ Γ, ⟪p,d⟫ ≤ ⟪q,d⟫) : ν q = d := by
  obtain ⟨C⟩ := h.charts q hq.1
  have hν := h.unit _ hq.1
  have hq' := h.angle _ hq
  by_contra hn
  have ht := (real_inner_le_one_of_norm_eq_one hν hd).lt_of_ne
    (fun he => hn ((inner_eq_one_iff_of_norm_eq_one hν hd).mp he))
  let v := vertical n - Real.cos θ • ν q
  have ho : ⟪v,ν q⟫ = 0 := by
    unfold v
    rw [inner_sub_left,real_inner_comm (ν q),real_inner_smul_left,hq',
      real_inner_self_eq_norm_sq,hν,one_pow,mul_one,sub_self]
  obtain ⟨a,ha⟩ := tangent_range hν C.inj_X C.tangent ho
  have hx : 0 < ⟪fderiv ℝ C.X C.center a,vertical n⟫ := by
    rw [ha]
    unfold v
    rw [inner_sub_left,real_inner_smul_left,hq',real_inner_self_eq_norm_sq,vertical_unit]
    nlinarith [angle_lt_one hθ,hθ.cos_pos]
  have hy : 0 < ⟪fderiv ℝ C.X C.center a,d⟫ := by
    rw [ha]
    unfold v
    rw [inner_sub_left,real_inner_smul_left,real_inner_comm d (vertical n)]
    exact sub_pos.mpr ((mul_lt_of_lt_one_right hθ.cos_pos ht).trans_le hv)
  have hc := C.smoothX.differentiableAt (by simp)
  have hl : Tendsto (fun t : ℝ => C.center + t • a) (𝓝[>] 0) (𝓝 C.center) := by
    simpa using (line_deriv C.center a 0).continuousAt.continuousWithinAt (s:=Ioi 0) |>.tendsto
  obtain ⟨t,h₁,h₂,h₃⟩ := ((rise_along hc hx).and
    ((rise_along hc hy).and (hl.eventually C.cut))).exists
  rw [C.base] at h₁ h₂
  exact h₂.not_ge (hm _ (h₃ ((show ⟪q,vertical n⟫ = 0 from hq.2).symm.le.trans h₁.le)).1)

theorem unique_normal (h : CapillarySurface θ Γ K ν) (hθ : Acute θ) (hq : q ∈ Γ)
    (hd : d ∈ normalCap n (Real.tan θ)) (hm : ∀ p ∈ Γ, ⟪p,d⟫ ≤ ⟪q,d⟫) : ν q = d := by
  obtain ⟨hd,hv⟩ := (mem_normalCap hθ).mp hd
  rcases (h.above hq).eq_or_lt with he|he
  · exact h.boundary_normal hθ ⟨hq,he.symm⟩ hd hv hm
  exact h.interior_normal hq he hd (hθ.cos_pos.trans_le hv) hm
    (hθ.cos_pos.trans_le (h.normal_height hq))

end CapillarySurface

end CapillaryLp

