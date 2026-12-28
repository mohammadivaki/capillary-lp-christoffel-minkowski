import CapillaryLp.RimCompare

/-! # The boundary estimate in Lemma 4.1 -/
noncomputable section

open Set Metric Filter Topology
open scoped RealInnerProductSpace ContDiff

namespace CapillaryLp

variable {n : ℕ} {R : ℝ} {u v : E n → ℝ} {x y : E n}

open Matrix
open scoped Matrix.Norms.Elementwise

variable {A c J : ℝ} {a : E n} {k : ℕ}

theorem cd3_area (hu : ContDiffAt ℝ 3 u x) (k : ℕ) :
    ContDiffAt ℝ 1 (area k u) x :=
  md_cd (cd3_Hess hu) (cd3_Hess (w_cd3 x)) k

theorem cd4_area (hu : ContDiffAt ℝ 4 u x) (k : ℕ) :
    ContDiffAt ℝ 2 (area k u) x :=
  md_cd (cd4_Hess hu) (cd4_Hess (w_cd4 x)) k

theorem D_area (hu : ContDiffAt ℝ 3 u x) (hkn : k ≤ n) (b : E n) :
    fderiv ℝ (area k u) x b =
      (k:ℝ) * slot k (Hess u x) (Hess w x) (fderiv ℝ (Hess u) x b) +
      ((n-k:ℕ):ℝ) * slot (n-k) (Hess w x) (Hess u x) (fderiv ℝ (Hess w) x b) := by
  have he := md_hasDeriv hkn
    (fderiv_line ((cd3_Hess hu).differentiableAt one_ne_zero) b)
    (fderiv_line ((cd3_Hess (w_cd3 x)).differentiableAt one_ne_zero) b)
  simp only [zero_smul,add_zero] at he
  exact (fderiv_line ((cd3_area hu k).differentiableAt one_ne_zero) b).unique he

theorem MaxRadius.rim_ineq (hm : MaxRadius R A u x a) (hR : 0 < R)
    (hu : Cap R u) (hc : C3 R u) (hx : ‖x‖ = R) (hk : 1 ≤ k) (hkn : k ≤ n) :
    A / w x^2 * slot k (Hess u x) (Hess w x) (Hess w x) ≤
      fderiv ℝ (area k u) x x + 4 * (n:ℝ) * area k u x := by
  let H := Hess u x
  let P := Hess w x
  have hh := (hu.Hess_posDef hm.mem).posSemidef
  have hp := (Hess_w_pos x).posSemidef
  have h1 := slot_nn hh hp (hm.rim_order hR hu hc hx) k
  rw [map_sub,map_add,map_smul,map_smul,slot_left hk hkn,smul_eq_mul,smul_eq_mul] at h1
  have h2 : -(3:ℝ) * ((n-k:ℕ):ℝ) * area k u x ≤
      ((n-k:ℕ):ℝ) * slot (n-k) P H (fderiv ℝ (Hess w) x x) := by
    rcases hkn.eq_or_lt with he|hl
    · simp [he]
    have h := slot_nn hp hh (w_radial_lower x) (n-k)
    rw [map_add,map_smul,slot_left (by omega) (by omega),smul_eq_mul,← md_rev _ _ hkn] at h
    change -(3:ℝ) * _ * md k (Hess u x) (Hess w x) ≤
      _ * slot _ (Hess w x) (Hess u x) _
    linarith only [mul_nonneg (Nat.cast_nonneg (α := ℝ) (n-k)) h]
  have h3 := mul_nonneg (div_pos hm.pos (pow_pos (w_pos x) 2)).le (slot_nn hh hp hp k)
  have hc' : (1:ℝ) ≤ k := by exact_mod_cast hk
  have ha := area_pos hu k hm.mem
  rw [D_area (hc _ hm.mem) hkn]
  unfold H P at h2
  rw [Nat.cast_sub hkn] at h2 ⊢
  change 0 < md k (Hess u x) (Hess w x) at ha
  unfold area mixedHess at h2 ⊢
  linarith only [h2,mul_nonneg (Nat.cast_nonneg (α := ℝ) k) h1,
    mul_nonneg (sub_nonneg.mpr hc') h3,
    mul_nonneg (sub_nonneg.mpr (Nat.cast_le (α := ℝ) |>.mpr hkn)) ha.le]

theorem MaxRadius.boundary (hm : MaxRadius R A u x a) (hR : 0 < R) (hu : Cap R u)
    (hc : C3 R u) (hx : ‖x‖ = R) (hk : 1 ≤ k) (hkn : k ≤ n)
    (hc' : 1 ≤ c) (hs : area k u x ≤ c * (Hess w x).det)
    (hd : fderiv ℝ (area k u) x x ≤ J * area k u x) :
    A ≤ (1+R^2) * c * (J+4*n) := by
  have hi := hm.rim_ineq hR hu hc hx hk hkn
  have ht := slot_trace_bound hk hkn (hu.Hess_posDef hm.mem) (Hess_w_pos x) hc' hs
  have hp := hm.pos
  have hw := w_pos x
  have h0 := zero_lt_one.trans_le hc'
  have hs' : A / w x^2 * area k u x ≤ c * (J+4*n) * area k u x := by
    calc
      _ ≤ A / w x^2 * (c * slot k (Hess u x) (Hess w x) (Hess w x)) :=
        mul_le_mul_of_nonneg_left ht (by positivity)
      _ = c * (A / w x^2 * slot k (Hess u x) (Hess w x) (Hess w x)) := by ring
      _ ≤ c * (fderiv ℝ (area k u) x x + 4 * n * area k u x) :=
        mul_le_mul_of_nonneg_left hi h0.le
      _ ≤ _ := by linarith only [mul_le_mul_of_nonneg_left hd h0.le]
  have hl := (div_le_iff₀ (pow_pos hw 2)).mp (le_of_mul_le_mul_right hs' (area_pos hu k hm.mem))
  rw [w_sq,hx] at hl
  linarith only [hl]


end CapillaryLp

