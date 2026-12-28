import CapillaryLp.LocalSurface

/-! # The vertical component of the outer normal -/
noncomputable section

open Set Metric Filter Topology
open scoped RealInnerProductSpace ContDiff

namespace CapillaryLp

variable {n : ℕ} {R : ℝ} {u v : E n → ℝ} {x y : E n}

variable {S T Ω : Set (E n)} {F G : E n → E n} {f g : E n → ℝ} {θ : ℝ} {k : ℕ}

open MeasureTheory

variable {p : ℝ} {φ s : E n → ℝ} {Γ : Set (E (n+1))} {X : E n → Space n}

variable {K : Solid (n+1)} {q d e₀ : E (n+1)} {ν : E (n+1) → E (n+1)}

theorem stationary_direction {A : E n →L[ℝ] E (n+1)} (hd : ‖d‖ = 1) (he : ‖e₀‖ = 1)
    (hi : Function.Injective A) (ho : ∀ a, ⟪A a,d⟫ = 0)
    (ht : ∀ a, ⟪A a,e₀⟫ = 0) : d = e₀ ∨ d = -e₀ := by
  have hp : ⟪e₀ - ⟪e₀,d⟫ • d,d⟫ = 0 := by
    rw [inner_sub_left,real_inner_smul_left,real_inner_self_eq_norm_sq,hd,one_pow,mul_one,sub_self]
  obtain ⟨a,ha⟩ := tangent_range hd hi ho hp
  have hz := ht a
  rw [ha,inner_sub_left,real_inner_smul_left,real_inner_self_eq_norm_sq,he,
    real_inner_comm e₀ d] at hz
  have hh : ⟪e₀,d⟫ = 1 ∨ ⟪e₀,d⟫ = -1 := by
    apply sq_eq_sq_iff_eq_or_eq_neg.mp
    nlinarith
  rcases hh with hh|hh
  · exact Or.inl ((inner_eq_one_iff_of_norm_eq_one he hd).mp hh).symm
  · right
    apply (inner_eq_one_iff_of_norm_eq_one (𝕜:=ℝ) hd (by rw [norm_neg,he])).mp
    rw [inner_neg_right,real_inner_comm e₀ d,hh,neg_neg]

theorem fderiv_inner_fixed {F : E n → E (n+1)} (hd : DifferentiableAt ℝ F x)
    (d : E (n+1)) (a : E n) :
    fderiv ℝ (fun z => ⟪F z,d⟫) x a = ⟪fderiv ℝ F x a,d⟫ := by
  rw [fderiv_inner_apply ℝ hd (differentiableAt_const d)]
  simp

namespace CapillarySurface

theorem mem (h : CapillarySurface θ Γ K ν) (hq : q ∈ Γ) : q ∈ K :=
  (h.outward _ hq).1

theorem above (h : CapillarySurface θ Γ K ν) (hq : q ∈ Γ) : 0 ≤ ⟪q,vertical n⟫ :=
  h.upper (h.mem hq)

theorem normal_cont (h : CapillarySurface θ Γ K ν) : ContinuousOn ν Γ := by
  intro q hq
  obtain ⟨C⟩ := h.charts q hq
  exact C.normal_cont

theorem interior_critical (h : CapillarySurface θ Γ K ν) (hq : q ∈ Γ)
    (hi : 0 < ⟪q,vertical n⟫) (hm : ∀ y ∈ Γ, ⟪ν q,vertical n⟫ ≤ ⟪ν y,vertical n⟫) :
    ν q = vertical n := by
  obtain ⟨C⟩ := h.charts q hq
  have hl : IsLocalMin (fun z => ⟪C.N z,vertical n⟫) C.center := by
    filter_upwards [C.interior_patch hi] with z hz
    simp only [C.normal,hz.2]
    exact hm _ hz.1
  have ht (a) : ⟪fderiv ℝ C.N C.center a,vertical n⟫ = 0 := by
    rw [← fderiv_inner_fixed (C.smoothN.differentiableAt (by simp)),hl.fderiv_eq_zero]
    rfl
  rcases stationary_direction (h.unit _ hq) (vertical_unit n) C.inj_N C.tangentN ht with he|he
  · exact he
  obtain ⟨p,hp,hz⟩ := h.contact
  have hh := (h.outward _ hq).2 _ (h.mem hp)
  change ⟪p,vertical n⟫ = 0 at hz
  rw [he,inner_neg_right,inner_neg_right,neg_le_neg_iff,hz] at hh
  exact (hi.not_ge hh).elim

theorem normal_height (h : CapillarySurface θ Γ K ν) (hq : q ∈ Γ) :
    Real.cos θ ≤ ⟪ν q,vertical n⟫ := by
  obtain ⟨x,hx,hm⟩ := h.compact.exists_isMinOn h.connected.nonempty
    (show ContinuousOn (fun p => ⟪ν p,vertical n⟫) Γ from h.normal_cont.inner continuousOn_const)
  refine le_trans ?_ (hm hq)
  rcases (h.above hx).eq_or_lt with he|he
  · exact (h.angle _ ⟨hx,he.symm⟩).symm.le
  · change Real.cos θ ≤ ⟪ν x,vertical n⟫
    rw [h.interior_critical hx he (fun _ hy => hm hy),real_inner_self_eq_norm_sq,vertical_unit,
      one_pow]
    exact Real.cos_le_one _

end CapillarySurface

end CapillaryLp

