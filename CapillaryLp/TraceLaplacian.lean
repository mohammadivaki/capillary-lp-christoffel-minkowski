import CapillaryLp.TraceCommutation
import CapillaryLp.ConormalRoot

/-! # Lemma 4.1 at an interior maximum of the sum of the principal radii -/

noncomputable section

open Set Metric Filter Topology Matrix
open scoped RealInnerProductSpace ContDiff Matrix.Norms.Elementwise

namespace CapillaryLp.TraceEstimate

variable {n k : ℕ} {R c : ℝ} {u : E n → ℝ} {x y : E n} {H P Q Y : Mat n}


private theorem contract (L : Mat n →L[ℝ] ℝ) (M : Mat n) :
    L M = ∑ i, ∑ j, L (Matrix.single i j 1) * M i j := by
  calc
    _ = L (∑ i, ∑ j, Matrix.single i j (M i j)) := congrArg L (matrix_eq_sum_single M)
    _ = _ := by
      rw [map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [mul_comm,← smul_eq_mul,← map_smul,smul_single,smul_eq_mul,mul_one]

set_option maxHeartbeats 600000 in
theorem commute (hu : ContDiffAt ℝ 4 u x) (A B : Mat n →L[ℝ] ℝ) :
    A (Hess (fun z => B (Hess u z)) x) = B (Hess (fun z => A (Hess u z)) x) := by
  have he (A B : Mat n →L[ℝ] ℝ) :
      A (Hess (fun z => B (Hess u z)) x) = ∑ i, ∑ j, ∑ l, ∑ m,
        A (Matrix.single i j 1) * B (Matrix.single l m 1) * D4 u x (e l) (e m) (e i) (e j) := by
    rw [contract]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [Hess_apply,linear_commute hu,contract B,Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [Hess_apply,← mul_assoc]
    apply congrArg (fun t : ℝ => A (Matrix.single i j 1) * B (Matrix.single l m 1) * t)
    exact D2_linear (pairOf (e i) (e j)) (cd4_D2 hu) (e l) (e m)
  rw [he,he B]
  conv_lhs =>
    arg 2; ext i; rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun l _ => ?_
  conv_lhs =>
    arg 2; ext i; rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun i _ =>
    Finset.sum_congr rfl fun j _ => ?_
  rw [mul_comm (A _),D4_pairs hu]

theorem tr_pull (hn : 1 ≤ n) {z : E n} (hp : 0 < factor x z)
    (hu : ContDiffAt ℝ 2 u (recenter x z)) :
    tr (Hess (pull x w) z) (Hess (pull x u) z) = sigma 1 u (recenter x z) := by
  have he := area_pull hp.ne' (w_cd2 (recenter x z)) hn
  unfold mixedHess at he
  rw [md_self,show area 1 w _ = _ from md_self _ _] at he
  rw [tr_eq hn,he,show md 1 (Hess (pull x u) z) (Hess (pull x w) z) = _ from area_pull hp.ne' hu hn,
    sigma,Nat.choose_one_right]
  have := (Hess_w_pos (recenter x z)).det_pos
  field_simp

/-- Commutation of the two covariant derivatives in an arbitrary direction. -/
theorem spherical_commute (hn : 1 ≤ n) (hu : Cap R u) (hc : ContDiffAt ℝ 4 u x)
    (hx : ‖x‖ < R) (b : E n) :
    covHess (sigma 1 u) x b b =
      tauLaplacian u x b - n * tau (support u) x b b + sigma 1 u x * metric x b b := by
  let F := Hess (pull x u)
  let G := fun d : Mat n × Mat n => tr d.2 d.1
  have hy := mem_disk.mpr hx.le
  have he : F 0 = Hess u x := Hess_pull_zero (hu.reg _ hy)
  have hf : ContDiffAt ℝ 2 F 0 := cd4_Hess (pull_cd0 hc)
  have hg : ContDiffAt ℝ 2 G (F 0,Hess w x) := tr_cd hn (Hess_w_pos x) _
  have hh : sigma 1 u ∘ recenter x =ᶠ[𝓝 0] fun z => G (F z,W x z) := by
    filter_upwards [recenter_mem hx,factor_pos x] with z hz ht
    exact (tr_pull hn ht (hu.reg _ hz)).symm
  rw [← centered_cov (sigma_one_cd hn hc),show D2 _ 0 = D2 (fun z => G (F z,W x z)) 0
    from D2V_congr hh,metric_correction x hf hg b,he]
  unfold G
  rw [center_correction hn (hu.Hess_posDef hy).isHermitian,tr_Hess hn,
    tau_laplace hn hc,tau_support (hu.reg _ hy),metric_eq,
    form_Hess (w_cd2 x),form_Hess (hu.reg _ hy)]
  unfold F
  ring

/-- Contract the commutation identity with the linearization at an interior point. -/
theorem upper (hn : 1 ≤ n) (hu : Cap R u) (hc : ContDiffAt ℝ 4 u x) (hx : ‖x‖ < R)
    (k : ℕ) (hk : 1 ≤ k) (hkn : k ≤ n) :
    tr (Hess w x) (Hess (linearArea k u x) 0) =
      slot k (Hess u x) (Hess w x) (covMatrix (sigma 1 u) x) -
      (1 / w x) * (sigma 1 u x * slot k (Hess u x) (Hess w x) (Hess w x) +
        2 * area k u x) := by
  let F := Hess (pull x u)
  let L := tr (Hess w x)
  let f := fun z => L (F z)
  have hy := mem_disk.mpr hx.le
  have hf : ContDiffAt ℝ 2 F 0 := cd4_Hess (pull_cd0 hc)
  have hfg := centered_cd (sigma_one_cd hn hc)
  have hp := Hess_w_pos x
  have hh := hu.Hess_posDef hy
  have hpos : 0 < sigma 1 u x := by
    have := area_pos hu 1 hy
    have := hp.det_pos
    rw [sigma,Nat.choose_one_right]
    positivity
  have hbf : ContDiffAt ℝ 2 f 0 := L.contDiff.contDiffAt.comp 0 hf
  let Y := sigma 1 u x • Hess w x + (2:ℝ) • Hess u x
  have hs : Y.IsHermitian := (hp.smul hpos).isHermitian.add
    (hh.smul (by norm_num : (0:ℝ) < 2)).isHermitian
  have he : Hess f 0 = covMatrix (sigma 1 u) x - (1/w x) • Y := by
    rw [centered_matrix (sigma_one_cd hn hc)]
    refine diag_ext (isHermitian_hessianMatrix hbf)
      ((isHermitian_hessianMatrix hfg).sub (hs.smul (star_trivial _))) fun b => ?_
    rw [form_sub,form_smul,form_Hess hbf,form_Hess hfg,
      centered_cov (sigma_one_cd hn hc),spherical_commute hn hu hc hx,
      tau_laplace hn hc,tau_support (hu.reg _ hy),metric_eq]
    unfold Y
    rw [form_add,form_smul,form_smul,form_Hess (w_cd2 x),form_Hess (hu.reg _ hy)]
    change D2 f 0 b b = D2 f 0 b b + _ - _ + _ - _
    ring
  unfold linearArea
  rw [commute (pull_cd0 hc)]
  change slot k (Hess u x) (Hess w x) (Hess f 0) = _
  rw [he]
  unfold Y
  rw [map_sub,map_smul,map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul,
    smul_eq_mul,slot_left hk hkn]
  rfl

variable {J q : ℝ} {φ : E n → ℝ}

variable {F : E n → ℝ}

theorem centered_power (hu : Cap R u) (hx : ‖x‖ < R)
    (hk : 1 ≤ k) (hkn : k ≤ n) (hf : ContDiffAt ℝ 2 F x)
    (hp : Positive R F) (he : ∀ y ∈ disk n R, F y ^ k = sigma k u y) (b : E n) :
    area k u x / F x * (covHess F x b b - ((n:ℝ)+2) / k * F x * metric x b b) =
      D2 (fun z => normalizedRoot k (area k u x) (Hess (pull x u) z,W x z)) 0 b b := by
  let d := -((n:ℝ)+2)/k
  let G := fun z => pull x w z ^ d * (F ∘ recenter x) z
  let m := area k u x
  have hy := mem_disk.mpr hx.le
  have hw := w_pos x
  have h₀ : 0 < pull x w 0 := by simpa
  have hf₀ := hp x hy
  have hg : ContDiffAt ℝ 2 G 0 :=
    ((pull_cd0 (w_cd2 x)).rpow_const_of_ne h₀.ne').mul (centered_cd hf)
  have he₀ : G 0 = w x ^ d * F x := by simp [G]
  have hg₀ : 0 < G 0 := by rw [he₀]; positivity
  have hm : 0 < m := area_pos hu k hy
  have hn : (0:ℝ) < n.choose k := by exact_mod_cast Nat.choose_pos hkn
  have hpow (z : E n) (hz : recenter x z ∈ disk n R) (ht : 0 < factor x z) :
      G z ^ k = (n.choose k:ℝ) * (area k u (recenter x z) / factor x z ^ (n + 2)) := by
    have hw' := w_pos (recenter x z)
    have h' : 0 < pull x w z := mul_pos ht hw'
    unfold G d
    rw [mul_pow,root_power hk h',Function.comp_apply,he _ hz,sigma,det_Hess_w,Real.rpow_neg h'.le,
      show (n:ℝ)+2 = ((n+2:ℕ):ℝ) by simp,Real.rpow_natCast,pull,mul_pow]
    field_simp
  have hh : G 0 ^ k = (n.choose k:ℝ) * m := by
    simpa [m] using hpow 0 (by simpa using hy) (by simp)
  have hl : (fun z => normalizedRoot k m (Hess (pull x u) z,W x z)) =ᶠ[𝓝 0]
      (m / G 0) • G := by
    filter_upwards [recenter_mem hx,factor_pos x] with z hz ht
    have hv : 0 < G z :=
      mul_pos (Real.rpow_pos_of_pos (mul_pos ht (w_pos _)) _) (hp _ hz)
    have ha : mixedHess k (pull x u) (pull x w) z / m = (G z / G 0)^k := by
      rw [area_pull ht.ne' (hu.reg _ hz) hkn,div_pow,hpow z hz ht,hh]
      field_simp
    have hk' : (0:ℝ) < k := by exact_mod_cast hk
    change m * (mixedHess k (pull x u) (pull x w) z / m) ^ (1 / (k:ℝ)) = m / G 0 * G z
    rw [ha,← Real.rpow_natCast,← Real.rpow_mul (div_pos hv hg₀).le,mul_one_div_cancel hk'.ne',
      Real.rpow_one]
    ring
  change _ = D2 (fun z => normalizedRoot k m (Hess (pull x u) z,W x z)) 0 b b
  rw [show D2 _ 0 = D2 ((m / G 0) • G) 0 from D2V_congr hl,D2_smul hg]
  change m / F x * _ = m / G 0 * D2 G 0 b b
  unfold G
  rw [power_product (pull_cd0 (w_cd2 x)) (centered_cd hf) h₀,D_pull_w_zero,pull_zero,
    D2_pull_zero (w_cd2 x),centered_cov hf,Function.comp_apply,recenter_zero,metric_eq,
    Real.rpow_sub_one hw.ne']
  simp
  have hd := Real.rpow_pos_of_pos hw d
  have hkpos : (0:ℝ) < k := by exact_mod_cast hk
  unfold d at hd ⊢
  field_simp
  ring


/-- Contraction of F^{ij} with a covariant tensor in the spherical metric. -/
def linearizedRoot (k : ℕ) (u : E n → ℝ) (x : E n) (A : Mat n) :=
  rootDirection k (Hess u x) (Hess w x) (w x • A)

set_option maxHeartbeats 800000 in
/-- Concavity and commutation before imposing the maximum condition on σ₁. -/
theorem trace_inequality (hu : Cap R u) (hx : ‖x‖ < R)
    (hc : ContDiffAt ℝ 4 u x) (hk : 1 ≤ k) (hkn : k ≤ n)
    (hf : ContDiffAt ℝ 2 F x) (hpos : Positive R F)
    (he : ∀ y ∈ disk n R, F y ^ k = sigma k u y) :
    linearizedRoot k u x (gMat x) * sigma 1 u x ≤
      linearizedRoot k u x (covMatrix (sigma 1 u) x) + n * F x - laplace F x := by
  let L := tr (Hess w x)
  let P := Hess w x
  let H := Hess u x
  let m := area k u x
  let l := ((n-k:ℕ):ℝ) / k
  let A := fun z => slot (n-k) P H (W x z)
  let d := ((n:ℝ)+2) / k / w x * m
  have hn := hk.trans hkn
  have hp := Hess_w_pos x
  have hy := mem_disk.mpr hx.le
  have hh := hu.Hess_posDef hy
  have ha : 0 < m := area_pos hu k hy
  have hfp := hpos _ hy
  have hL : ContDiffAt ℝ 2 A 0 := (slot _ _ _).contDiff.contDiffAt.comp 0 (W_cd _)
  have h₁ := linearArea_cd hc k
  have hb : (Hess (linearArea k u x) 0 + l • Hess A 0 -
      ((m / F x) • covMatrix F x - d • P)).PosSemidef := by
    rw [centered_matrix hf]
    refine psd_form (((isHermitian_hessianMatrix h₁).add
      ((isHermitian_hessianMatrix hL).smul (star_trivial _))).sub
      (((isHermitian_hessianMatrix (centered_cd hf)).smul (star_trivial _)).sub
        (hp.isHermitian.smul (star_trivial _)))) fun b => ?_
    have h := (centered_power hu hx hk hkn hf hpos he b).le.trans (root_compare hu hx hc hk hkn b)
    rw [form_sub,form_sub,form_smul,form_smul,form_add,form_smul,form_Hess h₁,form_Hess hL,
      form_Hess (centered_cd hf),centered_cov hf,form_Hess (w_cd2 x)]
    rw [metric_eq] at h
    apply sub_nonneg.mpr
    refine le_trans (le_of_eq ?_) h
    change m / F x * _ - d * _ = m / F x * _
    unfold d
    field_simp
  have hl := tr_mono hp hb
  rw [map_sub,map_smul,map_smul,map_add,map_smul,smul_eq_mul,smul_eq_mul,smul_eq_mul,
    tr_self hn hp] at hl
  have hc' : l * L (Hess A 0) = -(l * ((n+2)/w x)) * m := by
    unfold L A W
    rw [commute (pull_cd0 (w_cd4 x))]
    change l * slot (n-k) P H (Hess (fun z => tr P (W x z)) 0) = _
    rw [W_trace hn,map_smul,smul_eq_mul]
    rcases hkn.eq_or_lt with rfl|hlt
    · simp [l]
    rw [slot_left (by omega) (by omega),← md_rev _ _ hkn]
    change l * (_ * m) = _
    ring
  have hupp := upper hn hu hc hx k hk hkn
  change m / F x * L (covMatrix F x) - d * n ≤
    L (Hess (linearArea k u x) 0) + l * L (Hess A 0) at hl
  rw [hc'] at hl
  have hupp' := hl.trans (add_le_add_left hupp.le _)
  have hf' : ((n.choose k:ℝ) * md k H P / P.det) ^ (1 / (k:ℝ)) = F x := by
    change sigma k u x ^ _ = _
    rw [← he _ hy,one_div,← Real.rpow_natCast,Real.rpow_rpow_inv hfp.le (by exact_mod_cast
      (show k ≠ 0 by omega))]
  unfold l d at hupp'
  rw [Nat.cast_sub hkn] at hupp'
  have hw := w_pos x
  have hk' : 0 < (k:ℝ) := by exact_mod_cast hk
  unfold linearizedRoot
  rw [gMat_eq,smul_inv_smul₀ hw.ne',rootDirection_eq hk hkn hh hp,
    rootDirection_eq hk hkn hh hp,hf',map_smul,smul_eq_mul,laplace,metric_trace hn]
  change F x * slot k H P P / m * sigma 1 u x ≤
    F x * (w x * slot k H P (covMatrix (sigma 1 u) x)) / m + n * F x - w x * L (covMatrix F x)
  change m / F x * _ - _ ≤ _ - _ * (_ + 2 * m) + _ at hupp'
  field_simp at hupp' ⊢
  apply le_of_mul_le_mul_left _ hk'
  linarith only [hupp']

/-- At the maximum, the covariant Hessian of σ₁ is negative semidefinite. -/
theorem laplace_inequality (hu : Cap R u) (hx : ‖x‖ < R)
    (hc : ContDiffAt ℝ 4 u x) (hk : 1 ≤ k) (hkn : k ≤ n)
    (hf : ContDiffAt ℝ 2 F x) (hpos : Positive R F)
    (he : ∀ y ∈ disk n R, F y ^ k = sigma k u y)
    (hm : IsMaxOn (sigma 1 u) (disk n R) x) :
    (n.choose k:ℝ) ^ (1 / (k:ℝ)) * sigma 1 u x ≤ n * F x - laplace F x := by
  have hn := hk.trans hkn
  have hy := mem_disk.mpr hx.le
  have hp := Hess_w_pos x
  have hh := hu.Hess_posDef hy
  have hw := w_pos x
  have hσ : 0 ≤ sigma 1 u x := by
    have := area_pos hu 1 hy
    have := hp.det_pos
    rw [sigma,Nat.choose_one_right]
    positivity
  have hs := sigma_one_cd hn hc
  have hfg := centered_cd hs
  have hmax : ∀ᶠ z in 𝓝 0, (sigma 1 u ∘ recenter x) z ≤ sigma 1 u x := by
    filter_upwards [recenter_mem hx] with z hz
    exact hm hz
  have he₀ : (sigma 1 u ∘ recenter x) 0 = sigma 1 u x := by simp
  have hneg : (-covMatrix (sigma 1 u) x).PosSemidef := by
    rw [centered_matrix hs]
    refine psd_form (isHermitian_hessianMatrix hfg).neg fun b => ?_
    have hb := local_second hfg contDiffAt_const he₀ hmax b
    have hz : D2 (fun _ : E n => sigma 1 u x) 0 = 0 := by simp [D2]
    rw [hz] at hb
    have hform (A : Mat n) : form (-A) b b = -form A b b := by
      rw [← neg_one_smul ℝ A,form_smul,neg_one_mul]
    rw [hform,form_Hess hfg,neg_nonneg]
    exact hb
  have ht : (n.choose k:ℝ) ^ (1 / (k:ℝ)) ≤ linearizedRoot k u x (gMat x) := by
    rw [linearizedRoot,gMat_eq,smul_inv_smul₀ hw.ne',rootDirection_eq hk hkn hh hp]
    exact root_trace hk hkn hh hp
  have hlin : linearizedRoot k u x (covMatrix (sigma 1 u) x) ≤ 0 := by
    have h := slot_nn hh.posSemidef hp.posSemidef hneg k
    rw [map_neg,neg_nonneg] at h
    rw [linearizedRoot,rootDirection_eq hk hkn hh hp,map_smul,smul_eq_mul]
    have := hp.det_pos
    have := md_pos hh hp k
    exact div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos
      (by positivity) (mul_nonpos_of_nonneg_of_nonpos hw.le h)) (by positivity)
  have h := trace_inequality hu hx hc hk hkn hf hpos he
  linarith only [mul_le_mul_of_nonneg_right ht hσ,h,hlin]

end CapillaryLp.TraceEstimate
