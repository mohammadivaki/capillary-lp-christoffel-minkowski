import CapillaryLp.TraceProduct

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

/-- At a trace maximum the two metric derivatives contribute the trace term and twice the area. -/
theorem upper (hn : 1 ≤ n) (hu : Cap R u) (hc : ContDiffAt ℝ 4 u x) (hx : ‖x‖ < R)
    (hm : IsMaxOn (sigma 1 u) (disk n R) x) (k : ℕ) (hk : 1 ≤ k) (hkn : k ≤ n) :
    tr (Hess w x) (Hess (linearArea k u x) 0) ≤
      -(1 / w x) * (sigma 1 u x * slot k (Hess u x) (Hess w x) (Hess w x) +
        2 * area k u x) := by
  let F := Hess (pull x u)
  let G := fun d : Mat n × Mat n => tr d.2 d.1
  let L := tr (Hess w x)
  let f := fun z => L (F z)
  have hy := mem_disk.mpr hx.le
  have he : F 0 = Hess u x := Hess_pull_zero (hu.reg _ hy)
  have hf : ContDiffAt ℝ 2 F 0 := cd4_Hess (pull_cd0 hc)
  have hg : ContDiffAt ℝ 2 G (F 0,Hess w x) := tr_cd hn (Hess_w_pos x) _
  have hg' : ContDiffAt ℝ 2 G (F 0,W x 0) := by rwa [W_zero]
  have hfg : ContDiffAt ℝ 2 (fun z => G (F z,W x z)) 0 := hg'.comp (g:=G) 0 (hf.prodMk (W_cd x))
  have hmax : ∀ᶠ z in 𝓝 0, G (F z,W x z) ≤ sigma 1 u x := by
    filter_upwards [recenter_mem hx,factor_pos x] with z hz ht
    exact (tr_pull hn ht (hu.reg _ hz)).le.trans (hm hz)
  have he₀ : G (F 0,W x 0) = sigma 1 u x := by
    rw [he,W_zero]; exact tr_Hess hn _ _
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
  have hle : (-(1/w x) • Y - Hess f 0).PosSemidef := by
    refine psd_form ((hs.smul (star_trivial _)).sub (isHermitian_hessianMatrix hbf)) fun b => ?_
    have hb := local_second hfg contDiffAt_const he₀ hmax b
    rw [metric_correction x hf hg b,he] at hb
    unfold G at hb
    have hz : D2 (fun _ : E n => sigma 1 u x) 0 = 0 := by simp [D2]
    rw [center_correction hn hh.isHermitian,tr_Hess hn,hz] at hb
    change D2 f 0 b b + _ ≤ (0:ℝ) at hb
    rw [form_sub,form_smul,form_Hess hbf]
    unfold Y
    rw [form_add,form_smul,form_smul]
    simp only [div_eq_mul_inv] at hb ⊢
    linarith only [hb]
  have hs' := slot_mono hh.posSemidef hp.posSemidef hle k
  unfold Y at hs'
  rw [map_smul,map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul,smul_eq_mul,slot_left hk hkn] at hs'
  unfold linearArea
  rw [commute (pull_cd0 hc)]
  exact hs'

variable {J q : ℝ} {φ : E n → ℝ}

/-- Separate the term containing the Hessian of the support from the terms involving
only the support, the gradient and the prescribed density. -/
theorem centered_power (hu : Solves R k q φ u) (hx : ‖x‖ < R)
    (hk : 1 ≤ k) (hkn : k ≤ n) (hφ : Positive R φ)
    (ht : ContDiffAt ℝ 2 (testDensity k q φ x (u x) (gradient u x)) 0) (b : E n) :
    area k u x * (D2 (testDensity k q φ x (u x) (gradient u x)) 0 b b +
      (q-1) / k * (D2 u x b b / u x)) =
      D2 (fun z => normalizedRoot k (area k u x) (Hess (pull x u) z,W x z)) 0 b b := by
  let v := tangentValue x (u x) (gradient u x)
  let a := (q-1)/(k:ℝ)
  let s := support u ∘ recenter x
  let t := testDensity k q φ x (u x) (gradient u x)
  let z := support v ∘ recenter x
  let G := fun y => t y / z y ^ a
  let F := fun y => s y ^ a * G y
  have hm := mem_disk.mpr hx.le
  have hp := hu.pos _ hm
  have hw := w_pos x
  have hs : 0 < support u x := div_pos hp hw
  have h₀ : t 0 = 1 := testDensity_zero hkn (hφ _ hm) hp q _
  have hs₀ : s 0 = support u x := by simp [s]
  have hz₀ : z 0 = support u x := by simp [z,v,support]
  have hp₀ : 0 < z 0 := by rwa [hz₀]
  have hcd (f : E n → ℝ) (hf : ContDiffAt ℝ 2 f x) :
      ContDiffAt ℝ 2 (support f ∘ recenter x) 0 :=
    (show ContDiffAt ℝ 2 (support f) (recenter x 0) by
      rw [recenter_zero]; exact hf.div (w_cd2 x) (w_pos x).ne').comp 0 (recenter_cd0 _)
  have hz := hcd v (tangent_jet u x).1
  have hG : ContDiffAt ℝ 2 G 0 := ht.div (hz.rpow_const_of_ne hp₀.ne') (by positivity)
  have hF : ContDiffAt ℝ 2 F 0 :=
    ((hcd _ (hu.cap.reg _ hm)).rpow_const_of_ne (show s 0 ≠ 0 by rw [hs₀]; exact hs.ne')).mul hG
  have hv : ∀ᶠ y in 𝓝 0, 0 < z y := hz.continuousAt.eventually (lt_mem_nhds hp₀)
  have hT : (fun y => z y ^ a * G y) =ᶠ[𝓝 0] t := by
    filter_upwards [hv] with y hy
    exact mul_div_cancel₀ _ (Real.rpow_pos_of_pos hy _).ne'
  have ha := area_pos hu.cap k hm
  have he : F 0 = 1 := by
    unfold F
    rw [hs₀,← hz₀]
    exact hT.self_of_nhds.trans h₀
  have hpos : ∀ᶠ y in 𝓝 0, 0 < F y :=
    hF.continuousAt.eventually (lt_mem_nhds (by rw [he]; norm_num))
  have hl : (fun z => normalizedRoot k (area k u x) (Hess (pull x u) z,W x z)) =ᶠ[𝓝 0]
      area k u x • F := by
    filter_upwards [recenter_mem hx,factor_pos x,hv,hpos] with y hy hfy hvy hFy
    have hvy' : 0 < v (recenter x y) :=
      (div_pos_iff_of_pos_right (w_pos _)).mp hvy
    have hh : F y ^ k * area k u x = mixedHess k (pull x u) (pull x w) y := by
      rw [area_pull hfy.ne' (hu.cap.reg _ hy) hkn,hu.area_eq hkn hm,hu.area_eq hkn hy]
      exact support_scale hk (hu.pos _ hy) hvy'
        (testDensity_pow hk hkn (hφ _ hm) hp hfy (hφ _ hy) hvy' q)
    change area k u x * (mixedHess k (pull x u) (pull x w) y / area k u x) ^ _ = area k u x * F y
    have hkp : 0 < (k:ℝ) := by exact_mod_cast hk
    rw [← hh,mul_div_cancel_right₀ _ ha.ne',← Real.rpow_natCast,
      ← Real.rpow_mul hFy.le,mul_one_div_cancel hkp.ne',Real.rpow_one]
  rw [show D2 _ 0 = D2 (area k u x • F) 0 from D2V_congr hl,D2_smul hF]
  have he' : D2 F 0 b b = D2 t 0 b b + a * (D2 u x b b / u x) := by
    have h' := product_difference (hu.cap.reg _ hm) hp hG a b
    change D2 F 0 b b = D2 (fun y => z y ^ a * G y) 0 b b + _ at h'
    rw [show D2 (fun y => z y ^ a * G y) 0 = D2 t 0 from D2V_congr hT] at h'
    rw [h']
    unfold G
    rw [h₀,hz₀,Real.rpow_sub_one hs.ne']
    have hpow := Real.rpow_pos_of_pos hs a
    have hsw : support u x * w x = u x := div_mul_cancel₀ _ hw.ne'
    field_simp
    grind
  change _ = area k u x * D2 F 0 b b
  rw [he']

/-- The interior inequality of Lemma 4.1 divided by the value of the kth root and
multiplied by the mixed discriminant. The last parenthesis is the spherical Laplacian
of the prescribed kth root divided by its value. The factor from the determinant of
the reference Hessian contributes n(n+2)/k in the centered chart. -/
theorem laplace_inequality (hu : Solves R k q φ u) (hx : ‖x‖ < R)
    (hc : ContDiffAt ℝ 4 u x) (hk : 1 ≤ k) (hkn : k ≤ n)
    (hφ : Positive R φ)
    (ht : ContDiffAt ℝ 2 (testDensity k q φ x (u x) (gradient u x)) 0)
    (hm : IsMaxOn (sigma 1 u) (disk n R) x) :
    let T := testDensity k q φ x (u x) (gradient u x)
    let L := tr (Hess w x)
    sigma 1 u x * slot k (Hess u x) (Hess w x) (Hess w x) ≤
      n * area k u x - area k u x *
      (w x * (L (Hess T 0) + (q-1) / k / u x * sigma 1 u x) + (n:ℝ) * (n+2) / k) := by
  let T := testDensity k q φ x (u x) (gradient u x)
  let L := tr (Hess w x)
  let d := (q-1) / k / u x
  let P := Hess w x
  let H := Hess u x
  let m := area k u x
  let l := ((n-k:ℕ):ℝ) / k
  let A := fun z => slot (n-k) P H (W x z)
  have hn := hk.trans hkn
  have hp := Hess_w_pos x
  have hy := mem_disk.mpr hx.le
  have hh := hu.cap.Hess_posDef hy
  have ha := area_pos hu.cap k hy
  have hL : ContDiffAt ℝ 2 A 0 := (slot _ _ _).contDiff.contDiffAt.comp 0 (W_cd _)
  have h₁ := linearArea_cd hc k
  have hb : (Hess (linearArea k u x) 0 + l • Hess A 0 -
      m • (Hess T 0 + d • H)).PosSemidef := by
    refine psd_form (((isHermitian_hessianMatrix h₁).add
      ((isHermitian_hessianMatrix hL).smul (star_trivial _))).sub
      (((isHermitian_hessianMatrix ht).add (hh.isHermitian.smul (star_trivial _))).smul
        (star_trivial _))) fun b => ?_
    have h := (centered_power hu hx hk hkn hφ ht b).le.trans (root_compare hu.cap hx hc hk hkn b)
    rw [form_sub,form_smul,form_add,form_smul,form_add,form_smul,form_Hess h₁,form_Hess hL,
      form_Hess ht,form_Hess (hu.cap.reg _ hy)]
    unfold A H P W m l d
    unfold W at h
    simp only [div_eq_mul_inv] at h ⊢
    linarith only [h]
  have hl := tr_mono hp hb
  rw [map_smul,map_add,map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul,smul_eq_mul,
    tr_Hess hn] at hl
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
  have hupp := upper hn hu.cap hc hx hm k hk hkn
  change m * (L (Hess T 0) + d * sigma 1 u x) ≤
    L (Hess (linearArea k u x) 0) + l * L (Hess A 0) at hl
  rw [hc'] at hl
  have hupp' := hl.trans (add_le_add_left hupp _)
  unfold l at hupp'
  rw [Nat.cast_sub hkn] at hupp'
  have := w_pos x
  have hk' : 0 < (k:ℝ) := by exact_mod_cast hk
  change sigma 1 u x * _ ≤ n * m - m * (w x * (L (Hess T 0) + d * sigma 1 u x) + _)
  change m * _ ≤ _ * (_ + 2 * m) + _ at hupp'
  field_simp at hupp' ⊢
  linarith only [hupp']

theorem lower (hn : 1 ≤ n) (x : E n) (hJ : 0 ≤ J) {T : E n → ℝ}
    (ht : ContDiffAt ℝ 2 T 0) (hD : ∀ a : E n, ‖a‖ = 1 → -J ≤ D2 T 0 a a) :
    -(n * J * w x^3) ≤ tr (Hess w x) (Hess T 0) := by
  let c := J * w x^3
  have hw := Hess_w_pos x
  have hc : 0 ≤ c := by unfold c; have := w_pos x; positivity
  have ho : (Hess T 0 + c • Hess w x).PosSemidef := by
    refine psd_form ((isHermitian_hessianMatrix ht).add (hw.posSemidef.smul hc).isHermitian) ?_
    have hb : ∀ b, -D2 T 0 b b ≤ c * D2 w x b b := by
      change ∀ b, (-D2 T 0) b b ≤ c * D2 w x b b
      apply bil_bound_unit
      intro b hb
      change -D2 T 0 b b ≤ _
      have hd := w_lower x b
      rw [hb,one_pow] at hd
      unfold c
      linarith only [hD b hb,mul_le_mul_of_nonneg_left hd hJ]
    intro b
    rw [form_add,form_smul,form_Hess ht,form_Hess (w_cd2 x)]
    linarith only [hb b]
  have he := tr_mono hw (Y:=0) (by rwa [sub_zero] : (Hess T 0 + c • Hess w x - 0).PosSemidef)
  rw [map_zero,map_add,map_smul,smul_eq_mul,tr_self hn hw] at he
  unfold c at he
  linarith only [he]

theorem interior (hu : Solves R k q φ u) (hx : ‖x‖ < R)
    (hc : ContDiffAt ℝ 4 u x) (hk : 1 ≤ k) (hkn : k ≤ n) (hq : 1 ≤ q)
    (hφ : Positive R φ) (hc' : 1 ≤ c) (hs : area k u x ≤ c * (Hess w x).det)
    (ht : ContDiffAt ℝ 2 (testDensity k q φ x (u x) (gradient u x)) 0) (hJ : 0 ≤ J)
    (hD : ∀ a : E n, ‖a‖ = 1 → -J ≤ D2 (testDensity k q φ x (u x) (gradient u x)) 0 a a)
    (hm : IsMaxOn (sigma 1 u) (disk n R) x) :
    sigma 1 u x ≤ n * J * (1+R^2)^2 * c := by
  have hn := hk.trans hkn
  have hupp := laplace_inequality hu hx hc hk hkn hφ ht hm
  have hlow := lower hn x hJ ht hD
  have hh := hu.cap.Hess_posDef (mem_disk.mpr hx.le)
  have hw := Hess_w_pos x
  have hp := w_pos x
  have hsl : 0 < slot k (Hess u x) (Hess w x) (Hess w x) := by
    rw [slot_right hk hkn]
    exact md_pos hh hw _
  have htr : area k u x ≤ c * slot k (Hess u x) (Hess w x) (Hess w x) :=
    trace_bound hk hkn hh hw hc' hs
  have hq' : 0 ≤ (q-1) / k / u x * sigma 1 u x := by
    have hm := mem_disk.mpr hx.le
    have hp' := hu.pos _ hm
    have ha := area_pos hu.cap k hm
    have hb := area_pos hu.cap 1 hm
    have hd := hw.det_pos
    have := sub_nonneg.mpr hq
    unfold sigma
    positivity
  have ha := area_pos hu.cap k (mem_disk.mpr hx.le)
  have hk' : 0 < (k:ℝ) := by exact_mod_cast hk
  have h₂ : (n:ℝ) ≤ n * (n+2:ℝ) / k := by
    rw [le_div_iff₀ hk']
    exact mul_le_mul_of_nonneg_left ((Nat.cast_le.mpr hkn).trans
      (le_add_of_nonneg_right (by norm_num))) (Nat.cast_nonneg _)
  have h₁ : sigma 1 u x ≤ n * J * (w x ^ 2)^2 * c := by
    apply le_of_mul_le_mul_right _ hsl
    have h₃ := mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left
      (add_le_add hlow hq') hp.le) h₂) ha.le
    linarith only [hupp,h₃,mul_le_mul_of_nonneg_left htr
      (show 0 ≤ n * J * (w x ^ 2)^2 by positivity)]
  have hw' : w x^2 ≤ 1 + R^2 := by rw [w_sq]; gcongr
  have := zero_lt_one.trans_le hc'
  calc
    _ ≤ n * J * (w x ^ 2)^2 * c := h₁
    _ ≤ _ := by gcongr

end CapillaryLp.TraceEstimate
