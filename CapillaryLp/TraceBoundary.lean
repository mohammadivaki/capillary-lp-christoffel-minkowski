import CapillaryLp.TraceRim
import CapillaryLp.TraceMinors

/-! # Lemma 4.1 at a boundary maximum of the sum of the principal radii -/

noncomputable section

open Set Metric Filter Topology Matrix
open scoped RealInnerProductSpace ContDiff Matrix.Norms.Elementwise

namespace CapillaryLp.TraceEstimate

variable {n k : ℕ} {R c : ℝ} {u : E n → ℝ} {x y : E n} {H P Q Y : Mat n}


variable {r : ℝ}

theorem area_derivative (hR : 0 < R) (hu : Cap R u) (hc : C3 R u) (hx : ‖x‖ = R)
    (he : D2 u x x x = r * D2 w x x x) :
    ∃ B : ℝ, ∀ j, 1 ≤ j → j ≤ n →
      fderiv ℝ (area j u) x x + (n+2) * (‖x‖^2 / w x^2) * area j u x =
        j * (B * slot j (Hess u x) (Hess w x) (normalPart x)
          + (1/w x^2) * (r * slot j (Hess u x) (Hess w x) (Hess w x) - area j u x)) := by
  obtain ⟨γ,hγ⟩ := tangent_slots hR hu hc hx he
  have hx' : x ≠ 0 := norm_pos_iff.mp (by rwa [hx])
  have hm := mem_disk.mpr hx.le
  let η := ‖x‖^2 / w x^2
  refine ⟨γ + 2 * η * r,fun j hj hj' => ?_⟩
  have h₀ := normal_expansion (principal hR hu hx he) (hu.Hess_posDef hm).isHermitian hx' hj'
  have hl : ((n-j:ℕ):ℝ) * slot (n-j) (Hess w x) (Hess u x) (Hess w x) =
      ((n-j:ℕ):ℝ) * area j u x := by
    rcases hj'.eq_or_lt with rfl|hlt
    · simp
    rw [slot_left (by omega) (by omega),← md_rev _ _ hj']
    rfl
  have hη : 1/w x^2 = 1 - η := by
    unfold η
    have := w_pos x
    field_simp
    rw [w_sq]
    ring
  rw [D_area (hc _ hm) hj',hγ j hj hj',metric_derivative hx',map_sub,map_smul,map_smul,
    smul_eq_mul,smul_eq_mul,hη]
  rw [Nat.cast_sub hj'] at hl h₀ ⊢
  unfold area mixedHess at hl ⊢
  unfold η
  linarith only [congrArg (fun t => ‖x‖^2 / w x^2 * t) hl,
    congrArg (fun t => 2 * (‖x‖^2 / w x^2) * t) h₀]

theorem maximum_derivative (hn : 1 ≤ n) (hu : ContDiffAt ℝ 3 u x)
    (hx : x ∈ disk n R) (hm : IsMaxOn (sigma 1 u) (disk n R) x) :
    0 ≤ fderiv ℝ (area 1 u) x x + (n+2) * (‖x‖^2 / w x^2) * area 1 u x := by
  let f (z : E n) := w z ^ (n+2) * area 1 u z
  have he (z : E n) : sigma 1 u z = n * f z := by
    rw [sigma,Nat.choose_one_right,det_Hess_w,div_inv_eq_mul]
    unfold f
    ring
  have hp : (0:ℝ) < n := by exact_mod_cast hn
  have hm' : ∀ y ∈ disk n R, -f x ≤ -f y := by
    intro y hy
    have h : sigma 1 u y ≤ sigma 1 u x := hm hy
    rw [he,he] at h
    exact neg_le_neg (le_of_mul_le_mul_left h hp)
  have hd := (cd3_area hu 1).differentiableAt one_ne_zero
  have hf : DifferentiableAt ℝ f x := ((w_diff x).pow _).mul hd
  have hb := min_radial_nonpos hf.neg hx hm'
  rw [fderiv_neg] at hb
  change -fderiv ℝ f x x ≤ 0 at hb
  rw [neg_nonpos] at hb
  have hw := fderiv_line (w_diff x) x
  rw [D_w,real_inner_self_eq_norm_sq] at hw
  have h := (fderiv_line hf x).unique ((hw.pow (n+2)).mul (fderiv_line hd x))
  simp only [Pi.pow_apply,zero_smul,add_zero,show n + 2 - 1 = n + 1 by omega,Nat.cast_add,Nat.cast_ofNat] at h
  rw [h] at hb
  have hw' := w_pos x
  apply nonneg_of_mul_nonneg_right _ (pow_pos hw' (n+2))
  rw [pow_add]
  field_simp
  rw [pow_succ,pow_add,show (n+2:ℝ) * (w x ^ n * w x) * (‖x‖^2 / w x) =
    (n+2:ℝ) * w x ^ n * ‖x‖^2 by field_simp] at hb
  linarith only [hb]

theorem coefficient_lower (hn : 1 ≤ n) (hx : x ≠ 0) {B : ℝ}
    (hb : 0 ≤ B * slot 1 (Hess u x) (Hess w x) (normalPart x)
          + (1/w x^2) * (r * slot 1 (Hess u x) (Hess w x) (Hess w x) - area 1 u x)) :
    sigma 1 u x - n * r ≤ w x^2 * B := by
  rw [slot_right le_rfl hn,Nat.sub_self,md_zero] at hb
  have hw := w_pos x
  have hh := normal_first hn (Hess u x) hx
  have hd := (Hess_w_pos x).det_pos
  rw [sigma,Nat.choose_one_right,sub_le_iff_le_add,div_le_iff₀ hd]
  have h := mul_nonneg (Nat.cast_nonneg (α:=ℝ) n) hb
  field_simp at h
  linarith only [h,congrArg (fun t => w x ^ 2 * B * t) hh]

end CapillaryLp.TraceEstimate
