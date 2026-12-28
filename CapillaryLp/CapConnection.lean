import CapillaryLp.CapMain
import CapillaryLp.Higher

/-! # The induced metric and the Levi-Civita connection of the translated sphere -/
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

variable {Φ Ψ σ : E (n+1) → ℝ}


theorem zeta_deriv (R : ℝ) (x : E n) :
    fderiv ℝ (zeta R) x = fderiv ℝ direction x :=
  ((direction_diff x).hasFDerivAt.sub_const _).fderiv

theorem zeta_immersion (R : ℝ) (x : E n) : Function.Injective (fderiv ℝ (zeta R) x) := by
  rw [zeta_deriv]
  exact (injective_iff_map_eq_zero _).mpr fun a ha => by_contra fun hh => D_direction_ne x hh ha

theorem zeta_tangent (R : ℝ) (x a : E n) : ⟪fderiv ℝ (zeta R) x a,direction x⟫ = 0 := by
  rw [zeta_deriv,D_direction,direction,ambient_inner,normal_eq_point]
  simpa only [← normal_eq_point] using dot_tangent (w_cd2 x) a

theorem zeta_metric (R : ℝ) (x a b : E n) :
    ⟪fderiv ℝ (zeta R) x a,fderiv ℝ (zeta R) x b⟫ = metric x a b := by
  rw [zeta_deriv,D_direction,D_direction,ambient_inner,metric]

theorem zeta_gauss (R : ℝ) (x a b : E n) :
    D2V (zeta R) x a b =
      fderiv ℝ (zeta R) x (connection x a b) - metric x a b • direction x := by
  have he : fderiv ℝ (zeta (n:=n) R) = fderiv ℝ direction := funext (zeta_deriv R)
  have hd : D2V direction x a b = ambient n (D2V normal x a b) :=
    D2_linear (ambient n).toContinuousLinearMap (normal_cd2 x) a b
  rw [show D2V (zeta R) x = D2V direction x by rw [D2V,he],hd,gauss_formula,
    map_sub,map_smul,zeta_deriv,D_direction,direction]

theorem connection_symmetric (x a b : E n) : connection x a b = connection x b a := by
  unfold connection
  module

theorem connection_metric (x a b c : E n) :
    HasDerivAt (fun t : ℝ => metric (x + t • a) b c)
      (metric x (connection x a b) c + metric x b (connection x a c)) 0 := by
  have hc : ContDiffAt ℝ 2 (zeta 1) x := (zeta_smooth n 1).contDiffAt.of_le (by simp)
  have hd := (D2V_line hc a b).inner ℝ (D2V_line hc a c)
  simp only [zero_smul,add_zero,zeta_gauss,inner_sub_left,inner_sub_right,real_inner_smul_left,
    real_inner_smul_right,zeta_metric,zeta_tangent,real_inner_comm (fderiv ℝ (zeta 1) x c)
      (direction x),mul_zero,sub_zero] at hd
  rwa [add_comm]

theorem zeta_height_deriv (R : ℝ) (x a : E n) :
    ⟪fderiv ℝ (zeta R) x a,vertical n⟫ = -⟪x,a⟫ / w x ^ 3 := by
  rw [zeta_deriv,D_direction,vertical_component]
  have he := congrArg Prod.snd (normal_D x a)
  simp only [Prod.snd_add,Prod.smul_snd,smul_eq_mul,D_w,normal] at he
  have hw := w_pos x
  field_simp at he ⊢
  linarith

theorem zeta_conormal (hθ : Acute θ) (hx : ‖x‖ = Real.tan θ) :
    Real.sin θ • fderiv ℝ (zeta (Real.tan θ)) x (mu (Real.tan θ) x) =
      Real.cos θ • direction x - vertical n := by
  have ht := hθ.tan_pos
  have hw := w_pos x
  have hc : (w x)⁻¹ = Real.cos θ := contact_angle hθ.cos_pos hx
  have hm : ⟪fderiv ℝ (zeta (Real.tan θ)) x (mu (Real.tan θ) x),vertical n⟫ = -Real.sin θ := by
    rw [zeta_height_deriv,mu,real_inner_smul_right,real_inner_self_eq_norm_sq,hx]
    have he : Real.tan θ * (w x)⁻¹ = Real.sin θ := by
      rw [hc,Real.tan_eq_sin_div_cos,div_mul_cancel₀ _ hθ.cos_pos.ne']
    nth_rw 1 [← he]
    field_simp
  have hu : ‖fderiv ℝ (zeta (Real.tan θ)) x (mu (Real.tan θ) x)‖^2 = 1 := by
    rw [← real_inner_self_eq_norm_sq,zeta_metric,mu_unit ht hx]
  rw [← sub_eq_zero,← norm_eq_zero,← sq_eq_zero_iff,norm_sub_sq_real,
    norm_sub_sq_real,inner_sub_right,real_inner_smul_left,real_inner_smul_left,real_inner_smul_left,
    real_inner_smul_right,zeta_tangent,hm,direction_vertical,hc,norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,
    mul_pow,mul_pow,hu,direction_unit,vertical_unit,sq_abs,sq_abs]
  nlinarith [Real.sin_sq_add_cos_sq θ]


end Wide

end CapillaryLp

