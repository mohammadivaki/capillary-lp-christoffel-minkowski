import CapillaryLp.Conjugate
import CapillaryLp.MixedMatrix
import CapillaryLp.Schur

/-! # The mixed normal and tangential entries under reflection -/
noncomputable section

open Set Metric Filter Topology TauCeti
open scoped NNReal RealInnerProductSpace ContDiff

namespace CapillaryLp.DiskSpace

variable {ι : Type} {n : ℕ} {R : ℝ} {α : ℝ≥0} {x y : E n}
    {X Y Z : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {f f' : E n → X} {g : E n → Y} {D : E n → E n →L[ℝ] X} {m j : ℕ}
    {u v : E n → ℝ} {a b : E n}


open Matrix
open scoped Matrix.Norms.Elementwise

namespace Frozen

variable {A : Mat n}

theorem mixed_zero (hs : A.IsHermitian) (ht : ∀ a, ⟪x,a⟫ = 0 → form A a a = 0)
    (ha : ⟪x,a⟫ = 0) (hb : ⟪x,b⟫ = 0) : form A a b = 0 := by
  let T := toBil n A
  have hh : T (a+b) (a+b) = 0 := by
    rw [show T = toBil n A from rfl,toBil_eq,ht _ (by rw [inner_add_right,ha,hb,add_zero])]
  simp [T] at hh
  simp only [toBil_eq,ht a ha,ht b hb,form_symm hs b a] at hh
  linarith

theorem flip_mixed (hx : x ≠ 0) (hs : A.IsHermitian)
    (ht : ∀ a, ⟪x,a⟫ = 0 → form A a a = 0) (hr : form A x x = 0) :
    conjugate (mirror x) A = -A := by
  let r (a : E n) := ⟪x,a⟫ / ‖x‖^2
  have hp (a : E n) : ⟪x,a - r a • x⟫ = 0 := by
    rw [inner_sub_right,real_inner_smul_right,real_inner_self_eq_norm_sq,
      show r a * ‖x‖^2 = ⟪x,a⟫ from div_mul_cancel₀ _ (pow_ne_zero _ (norm_ne_zero_iff.mpr hx)),sub_self]
  have hm (a : E n) : mirror x a = a - (2*r a) • x := by rw [mirror_apply]; unfold r; ring_nf
  refine form_ext fun a b => ?_
  have h := mixed_zero hs ht (hp a) (hp b)
  rw [form_conjugate,hm,hm,← neg_one_smul ℝ A,form_smul]
  simp [← toBil_eq] at h ⊢
  simp only [toBil_eq,hr,mul_zero] at h ⊢
  linarith

theorem kills_mixed (hx : x ≠ 0) (hs : A.IsHermitian)
    (ht : ∀ a, ⟪x,a⟫ = 0 → form A a a = 0) (hr : form A x x = 0)
    (L : DualMat n) (hl : ∀ B, L (conjugate (mirror x) B) = L B) : L A = 0 := by
  have he := hl A
  rw [flip_mixed hx hs ht hr,map_neg] at he
  linarith

end Frozen

end CapillaryLp.DiskSpace

