import CapillaryLp.NormalHeight

/-! # The translated spherical region in Euclidean space -/
noncomputable section

open Set Metric Filter Topology
open scoped RealInnerProductSpace ContDiff

namespace CapillaryLp

variable {n : ℕ} {R : ℝ} {u v : E n → ℝ} {x y : E n}

variable {S T Ω : Set (E n)} {F G : E n → E n} {f g : E n → ℝ} {θ : ℝ} {k : ℕ}

open MeasureTheory

variable {p : ℝ} {φ s : E n → ℝ} {Γ : Set (E (n+1))} {X : E n → Space n}

variable {K : Solid (n+1)} {q d e₀ : E (n+1)} {ν : E (n+1) → E (n+1)}

theorem pole_angle (n : ℕ) (hθ : Acute θ) :
    ambient n (pole n (Real.tan θ)) = Real.cos θ • vertical n := by
  rw [vertical,← map_smul,pole,Real.inv_sqrt_one_add_tan_sq hθ.cos_pos]
  simp

theorem mem_normalCap (hθ : Acute θ) :
    d ∈ normalCap n (Real.tan θ) ↔ ‖d‖ = 1 ∧ Real.cos θ ≤ ⟪d,vertical n⟫ := by
  constructor
  · rintro ⟨x,hx,rfl⟩
    refine ⟨direction_unit _,?_⟩
    rw [direction_vertical,← Real.inv_sqrt_one_add_tan_sq hθ.cos_pos]
    exact (inv_w_bound hθ.tan_pos.le _).mpr hx
  · rintro ⟨hd,hv⟩
    obtain ⟨z,rfl⟩ := (ambient n).surjective d
    rw [vertical_component] at hv
    have hz : z - pole n (Real.tan θ) ∈ sphericalCap n (Real.tan θ) := by
      refine ⟨sub_nonneg.mpr (by simpa [pole,Real.inv_sqrt_one_add_tan_sq hθ.cos_pos] using hv),?_⟩
      simp only [pole,Prod.fst_sub,Prod.snd_sub,sub_zero,sub_add_cancel]
      rw [← ambient_norm_sq,hd,one_pow]
    obtain ⟨x,hx,he⟩ := (chart_bijective n hθ.tan_pos).surjOn hz
    exact ⟨x,hx,congrArg (ambient n) (sub_left_inj.mp he)⟩

theorem mem_translatedCap (hθ : Acute θ) :
    q ∈ translatedCap n (Real.tan θ) ↔
      q ∈ upperHalf n ∧ ‖q + Real.cos θ • vertical n‖ = 1 := by
  have he : q ∈ translatedCap n (Real.tan θ) ↔
      shiftUp (Real.tan θ) q ∈ normalCap n (Real.tan θ) := by
    constructor
    · rintro ⟨x,hx,rfl⟩
      exact ⟨_,hx,(shiftUp_zeta _ x).symm⟩
    · rintro ⟨x,hx,hx'⟩
      exact ⟨_,hx,by rw [zeta,hx',shiftUp,shiftDown,add_sub_cancel_right]⟩
  rw [he,mem_normalCap hθ,shiftUp,pole_angle n hθ,inner_add_left,real_inner_smul_left,
    real_inner_self_eq_norm_sq,vertical_unit,one_pow,mul_one,and_comm]
  exact and_congr_left' (by simp [upperHalf])

theorem capWeight_angle (hθ : Acute θ) (q : E (n+1)) :
    capWeight (Real.tan θ) q =
      Real.sin θ ^ 2 - Real.cos θ * ⟪q,vertical n⟫ := by
  rw [capWeight,shiftUp,pole_angle n hθ,real_inner_smul_left,inner_add_right,
    real_inner_smul_right,real_inner_self_eq_norm_sq,vertical_unit,real_inner_comm q]
  nlinarith [Real.sin_sq_add_cos_sq θ]

theorem CapillarySurface.normal_mem (h : CapillarySurface θ Γ K ν) (hθ : Acute θ)
    (hq : q ∈ Γ) : ν q ∈ normalCap n (Real.tan θ) :=
  (mem_normalCap hθ).mpr ⟨h.unit _ hq,h.normal_height hq⟩

end CapillaryLp

