import CapillaryLp.TranslatedGauss

/-! # The support of the model and of the parallel hypersurface -/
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

variable {Z : E n → E (n+1)}

variable {j : ℕ} {u₀ : Space n}


def weight (θ : ℝ) (q : E (n+1)) :=
  Real.sin θ ^ 2 - Real.cos θ * ⟪q,vertical n⟫

theorem weight_eq (θ : ℝ) (q : E (n+1)) :
    weight θ q = 1 - Real.cos θ * ⟪translate θ q,vertical n⟫ := by
  rw [weight,translated_height]
  nlinarith [Real.sin_sq_add_cos_sq θ]

theorem weight_positive (hθ : Angle θ) (hq : q ∈ unitCap n θ) : 0 < weight θ q := by
  rw [weight_eq,sub_pos]
  have he := abs_real_inner_le_norm (translate θ q) (vertical n)
  rw [(mem_unitCap.mp hq).2,vertical_unit,one_mul] at he
  refine (le_abs_self _).trans_lt ?_
  rw [abs_mul]
  exact (mul_le_of_le_one_right (abs_nonneg _) he).trans_lt hθ.cos_abs

theorem weight_inner (hq : q ∈ unitCap n θ) : ⟪q,translate θ q⟫ = weight θ q := by
  have he := real_inner_self_eq_norm_sq (translate θ q)
  rw [(mem_unitCap.mp hq).2,one_pow] at he
  rw [weight_eq,real_inner_comm (translate θ q),eq_sub_iff_add_eq]
  rw [← real_inner_smul_right,← inner_add_right]
  exact he

theorem model_support (hn : 0 < n) (hθ : Angle θ) (hq : q ∈ unitCap n θ) :
    capSupport θ (unitCap n θ) (translate θ) q = weight θ q := by
  have hi := inverse_left (unit_surface hn hθ) hθ hq
  rw [translatedNormal,translate,add_sub_cancel_right] at hi
  rw [capSupport,hi,weight_inner hq]

theorem offset_inverse (hn : 0 < n) (h : CapillarySurface θ Γ K ν)
    (hθ : Angle θ) (ht : 0 < t) (hq : q ∈ unitCap n θ) :
    inverseNormal θ (capillaryOffset θ ν t '' Γ) (offsetNormal K ν θ t) q =
      inverseNormal θ Γ ν q + t • q := by
  obtain ⟨hp,he⟩ := inverse_right h hθ hq
  have hi := inverse_left (offset_surface hn h hθ ht) hθ (mem_image_of_mem _ hp)
  rw [translatedNormal,offset_normal h ht.le hp,← translatedNormal,he,capillaryOffset,he] at hi
  exact hi

theorem offset_support_add (hn : 0 < n) (h : CapillarySurface θ Γ K ν)
    (hθ : Angle θ) (ht : 0 < t) (hq : q ∈ unitCap n θ) :
    capSupport θ (capillaryOffset θ ν t '' Γ) (offsetNormal K ν θ t) q =
      capSupport θ Γ ν q + t * weight θ q := by
  rw [capSupport,offset_inverse hn h hθ ht hq,inner_add_left,real_inner_smul_left,
    weight_inner hq,capSupport]

theorem radius_half (hθ : Angle θ) : radius θ = Real.tan (θ/2) := by
  have ht := Real.tan_pos_of_pos_of_lt_pi_div_two (half_pos hθ.1)
    (show θ/2 < Real.pi/2 by linarith [hθ.2])
  rw [← sq_eq_sq₀ (radius_pos hθ).le ht.le,radius_sq hθ,div_eq_iff (by linarith [hθ.lower] :
    1+Real.cos θ ≠ 0),Real.tan_eq_sin_div_cos,div_pow]
  have hc := Real.cos_pos_of_mem_Ioo (x:=θ/2) ⟨by linarith [hθ.1,Real.pi_pos],by linarith [hθ.2]⟩
  have he := Real.cos_two_mul (θ/2)
  rw [mul_div_cancel₀ _ (two_ne_zero : (2:ℝ) ≠ 0)] at he
  rw [he,show Real.sin (θ/2)^2 = 1-Real.cos (θ/2)^2 by linarith [Real.sin_sq_add_cos_sq (θ/2)]]
  field_simp
  ring


end Wide

end CapillaryLp

