import CapillaryLp.TraceRim
import CapillaryLp.TraceMinors

/-! # Lemma 4.1 at a boundary maximum of the sum of the principal radii -/

noncomputable section

open Set Metric Filter Topology Matrix
open scoped RealInnerProductSpace ContDiff Matrix.Norms.Elementwise

namespace CapillaryLp.TraceEstimate

variable {n k : ℕ} {R c : ℝ} {u : E n → ℝ} {x y : E n} {H P Q Y : Mat n}


def rimBound (n : ℕ) (R J : ℝ) := (1+R^2) * (J+n+2) + n + 1

variable {J r : ℝ}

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

theorem rim_inequality {T S m a B D : ℝ} (hk : 1 ≤ k)
    (hr : 0 ≤ r) (ht : 0 ≤ T) (hm : 0 ≤ m) (hJ : 0 ≤ J)
    (hl : a - n * r ≤ (1+R^2) * B) (hd : D ≤ J * m)
    (he : D + (n+2) * (R^2 / (1+R^2)) * m =
        k * (B * T + (1/(1+R^2)) * (r * S - m))) (ht' : k * r * T ≤ m) :
    a * T + r * S ≤ rimBound n R J * m := by
  have hk' : (1:ℝ) ≤ k := by exact_mod_cast hk
  have h₀ : r * T ≤ m := le_trans (by
    rw [mul_assoc (k:ℝ)]
    exact le_mul_of_one_le_left (mul_nonneg hr ht) hk') ht'
  have h₁ : k * ((1+R^2) * B * T + r * S - m) ≤ (1+R^2) * (J+n+2) * m := by
    have hR : 0 < 1+R^2 := by positivity
    field_simp at he
    linarith only [he,mul_le_mul_of_nonneg_left hd hR.le,
      mul_nonneg (show 0 ≤ (n:ℝ)+2 by positivity) hm]
  have h₂ : (1+R^2) * B * T + r * S - m ≤ (1+R^2) * (J+n+2) * m := by
    apply le_of_mul_le_mul_left _ (zero_lt_one.trans_le hk')
    exact h₁.trans (le_mul_of_one_le_left (by positivity) hk')
  unfold rimBound
  linarith only [h₂,mul_le_mul_of_nonneg_right hl ht,mul_le_mul_of_nonneg_left h₀
    (Nat.cast_nonneg (α:=ℝ) n)]

theorem radial_coefficient {T S m a A : ℝ} (hc : 1 ≤ c) (hr : 0 ≤ r)
    (ht : 0 ≤ T) (hm : 0 < m) (ha : 0 ≤ a)
    (hi : a * T + r * S ≤ A * m) (hs : m ≤ c * S) (hmn : m ≤ (k * r + n * c) * T) :
    m ≤ (k * (A * c) + n * c) * T := by
  have hc' := zero_lt_one.trans_le hc
  have hS := pos_of_mul_pos_right (hm.trans_le hs) hc'.le
  have hT := pos_of_mul_pos_right (hm.trans_le hmn) (by positivity)
  have he : m / T - n * c ≤ k * r := by
    rw [sub_le_iff_le_add,div_le_iff₀ hT]
    exact hmn
  -- Substitute the minor estimate into the term containing the conormal radius.
  have hi' : (m / T - n * c) * S ≤ k * A * m := by
    refine (mul_le_mul_of_nonneg_right he hS.le).trans ?_
    rw [mul_assoc,mul_assoc]
    exact mul_le_mul_of_nonneg_left ((le_add_of_nonneg_left (mul_nonneg ha ht)).trans hi)
      (Nat.cast_nonneg _)
  have hA := nonneg_of_mul_nonneg_left
    ((add_nonneg (mul_nonneg ha ht) (mul_nonneg hr hS.le)).trans hi) hm
  rw [← div_le_iff₀ hT,← sub_le_iff_le_add]
  apply le_of_mul_le_mul_right _ hS
  rw [← mul_assoc (k:ℝ),mul_assoc ((k:ℝ) * A)]
  exact hi'.trans (mul_le_mul_of_nonneg_left hs (by positivity))

theorem boundary (hR : 0 < R) (hu : Cap R u) (hc : C3 R u) (hx : ‖x‖ = R)
    (hk : 2 ≤ k) (hkn : k ≤ n) (hc' : 1 ≤ c) (hs : area k u x ≤ c * (Hess w x).det)
    (hJ : 0 ≤ J) (hd : fderiv ℝ (area k u) x x ≤ J * area k u x)
    (hm : IsMaxOn (sigma 1 u) (disk n R) x) :
    sigma 1 u x ≤ (k * (rimBound n R J * c) + n * c) * rimBound n R J := by
  have hn : 1 ≤ n := by omega
  have hx' : x ≠ 0 := norm_pos_iff.mp (by rwa [hx])
  have hy := mem_disk.mpr hx.le
  let r := D2 u x x x / D2 w x x x
  have hw := D2_w_pos x hx'
  have hr : 0 < r := div_pos (hu.pos _ hy _ hx') hw
  have he : D2 u x x x = r * D2 w x x x := (div_mul_cancel₀ _ hw.ne').symm
  have hh := hu.Hess_posDef hy
  have hp := Hess_w_pos x
  have h₁ := normal_first hn (Hess u x) hx'
  have hm' := minor_bound hk hkn hh hp (normal_psd x) hc' hr.le hs h₁
    (fun _ _ hj => normal_expansion (principal hR hu hx he) hh.isHermitian hx' hj)
  have ht := slot_nn hh.posSemidef hp.posSemidef (normal_psd x) k
  have ht' : k * r * slot k (Hess u x) (Hess w x) (normalPart x) ≤ area k u x := by
    refine le_trans (le_add_of_nonneg_right ?_) (normal_expansion (principal hR hu hx he)
      hh.isHermitian hx' hkn).le
    exact mul_nonneg (Nat.cast_nonneg _) (slot_nn hp.posSemidef hh.posSemidef (normal_psd x) _)
  obtain ⟨B,hB⟩ := area_derivative hR hu hc hx he
  have h := maximum_derivative hn (hc _ hy) hy hm
  rw [hB 1 le_rfl hn,Nat.cast_one,one_mul] at h
  have hl := coefficient_lower hn hx' h
  have hd' := hB k (by omega) hkn
  rw [w_sq,hx] at hl hd'
  have h₀ := area_pos hu k hy
  have hi := rim_inequality (by omega : 1 ≤ k) hr.le ht h₀.le hJ hl hd hd' ht'
  have ha : 0 ≤ sigma 1 u x := by
    rw [sigma]
    have := area_pos hu 1 hy
    have := hp.det_pos
    positivity
  have hs' : area k u x ≤ c * slot k (Hess u x) (Hess w x) (Hess w x) :=
    slot_trace_bound (by omega) hkn hh hp hc' hs
  have hlow := radial_coefficient hc' hr.le ht h₀ ha hi hs' hm'
  have hpos := pos_of_mul_pos_right (h₀.trans_le hlow) (by
    unfold rimBound
    have := zero_lt_one.trans_le hc'
    positivity)
  have hnon := slot_nn hh.posSemidef hp.posSemidef hp.posSemidef k
  apply le_of_mul_le_mul_right _ hpos
  have hA : 0 ≤ rimBound n R J := by unfold rimBound; positivity
  linarith only [hi,mul_nonneg hr.le hnon,mul_le_mul_of_nonneg_left hlow hA]

end CapillaryLp.TraceEstimate
