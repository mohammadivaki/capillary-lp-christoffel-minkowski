import CapillaryLp.TraceRim
import CapillaryLp.PathTest

/-! # The prescribed power and the change of metric in Lemma 4.1 -/

noncomputable section

open Set Metric Filter Topology Matrix
open scoped RealInnerProductSpace ContDiff Matrix.Norms.Elementwise

namespace CapillaryLp.TraceEstimate

variable {n k : ℕ} {R c : ℝ} {u : E n → ℝ} {x y : E n} {H P Q Y : Mat n}


variable {a q : ℝ} {f g v φ : E n → ℝ}

/-- The product rule before taking the trace, with arbitrary positive support and density. -/
theorem power_product (hf : ContDiffAt ℝ 2 f x) (hg : ContDiffAt ℝ 2 g x) (hp : 0 < f x)
    (a : ℝ) (b : E n) :
    D2 (fun z => f z ^ a * g z) x b b =
      a * f x ^ (a-1) * g x * D2 f x b b +
      a * (a-1) * f x ^ (a-1-1) * (fderiv ℝ f x b)^2 * g x +
      2 * a * f x ^ (a-1) * fderiv ℝ f x b * fderiv ℝ g x b +
      f x ^ a * D2 g x b b := by
  have hh : ContDiffAt ℝ 2 (fun z => f z ^ a * g z) x :=
    (hf.rpow_const_of_ne hp.ne').mul hg
  have h := (Jet.along hh b).unique (((Jet.along hf b).rpow (by simpa) a).mul (Jet.along hg b))
  simp only [zero_smul,add_zero] at h
  change DD _ x b b = _
  rw [h]
  simp only [DD,D2]
  ring

theorem support_centered (hu : ContDiffAt ℝ 2 u x) (b : E n) :
    w x * D2 (support u ∘ recenter x) 0 b b =
      D2 u x b b - support u x * D2 w x b b := by
  have he : (fun z => pull x w z * (support u ∘ recenter x) z) =ᶠ[𝓝 0] pull x u := by
    filter_upwards with z
    rw [Function.comp_apply,support,pull,pull,mul_assoc,mul_div_cancel₀ _ (w_pos _).ne']
  have hc : ContDiffAt ℝ 2 (support u ∘ recenter x) 0 :=
    (show ContDiffAt ℝ 2 (support u) (recenter x 0) by
      rw [recenter_zero]; exact hu.div (w_cd2 x) (w_pos x).ne').comp 0 (recenter_cd0 _)
  have hh := congrArg (fun T : Bil n => T b b) (D2V_congr he)
  change D2 _ 0 b b = D2 (pull x u) 0 b b at hh
  rw [D2_mul (pull_cd0 (w_cd2 x)) hc,D_pull_w_zero,pull_zero,D2_pull_zero hu,
    D2_pull_zero (w_cd2 x),Function.comp_apply,recenter_zero] at hh
  simp at hh
  linarith only [hh]

theorem support_deriv (hu : ContDiffAt ℝ 2 u x) (b : E n) :
    w x * fderiv ℝ (support u ∘ recenter x) 0 b = fderiv ℝ u x b + tilt x b * u x := by
  have he : (fun z => pull x w z * (support u ∘ recenter x) z) = pull x u := by
    funext z
    rw [Function.comp_apply,support,pull,pull,mul_assoc,mul_div_cancel₀ _ (w_pos _).ne']
  have hc : ContDiffAt ℝ 2 (support u ∘ recenter x) 0 :=
    (show ContDiffAt ℝ 2 (support u) (recenter x 0) by
      rw [recenter_zero]; exact hu.div (w_cd2 x) (w_pos x).ne').comp 0 (recenter_cd0 _)
  rw [← D_pull_zero (cd2_diff hu),← he,
    fderiv_fun_mul (cd2_diff (pull_cd0 (w_cd2 x))) (cd2_diff hc),D_pull_w_zero,pull_zero]
  simp

theorem tangent_jet (u : E n → ℝ) (x : E n) :
    let v := tangentValue x (u x) (gradient u x)
    ContDiffAt ℝ 2 v x ∧ fderiv ℝ v x = fderiv ℝ u x ∧ D2 v x = 0 := by
  let L := fderiv ℝ u x
  let c := u x - L x
  have he : tangentValue x (u x) (gradient u x) = fun z => c + L z := by
    funext z
    rw [tangentValue,inner_gradient_left,map_sub]
    unfold c L
    ring
  dsimp only
  rw [he]
  exact ⟨contDiffAt_const.add L.contDiff.contDiffAt,(L.hasFDerivAt.const_add c).fderiv,
    D2_affine L c x⟩

theorem product_difference (hu : ContDiffAt ℝ 2 u x) (hp : 0 < u x)
    (hg : ContDiffAt ℝ 2 g 0) (a : ℝ) (b : E n) :
    let v := tangentValue x (u x) (gradient u x)
    D2 (fun z => (support u ∘ recenter x) z ^ a * g z) 0 b b =
      D2 (fun z => (support v ∘ recenter x) z ^ a * g z) 0 b b +
      a * support u x ^ (a-1) * g 0 * (D2 u x b b / w x) := by
  let v := tangentValue x (u x) (gradient u x)
  obtain ⟨hv,hd,h₂⟩ := tangent_jet u x
  have hcd (f : E n → ℝ) (hf : ContDiffAt ℝ 2 f x) :
      ContDiffAt ℝ 2 (support f ∘ recenter x) 0 :=
    (show ContDiffAt ℝ 2 (support f) (recenter x 0) by
      rw [recenter_zero]; exact hf.div (w_cd2 x) (w_pos x).ne').comp 0 (recenter_cd0 _)
  have he : support v x = support u x := by simp [v,support]
  have h₀ : (support v ∘ recenter x) 0 = support u x := by simp [he]
  have h₁ : (support u ∘ recenter x) 0 = support u x := by simp
  have hw := w_pos x
  have hs : 0 < support u x := div_pos hp hw
  have hv' : fderiv ℝ (support v ∘ recenter x) 0 b = fderiv ℝ (support u ∘ recenter x) 0 b := by
    apply mul_left_cancel₀ hw.ne'
    rw [support_deriv hv,support_deriv hu,hd,tangentValue_self]
  have hh : D2 (support u ∘ recenter x) 0 b b =
      D2 (support v ∘ recenter x) 0 b b + D2 u x b b / w x := by
    apply mul_left_cancel₀ hw.ne'
    rw [mul_add,mul_div_cancel₀ _ hw.ne',support_centered hu,support_centered hv,h₂]
    simp [support]
    ring
  dsimp only
  rw [power_product (hcd _ hu) hg (h₁.symm ▸ hs),power_product (hcd _ hv) hg (h₀.symm ▸ hs),
    h₁,h₀,hv',hh]
  ring

theorem root_power (hk : 1 ≤ k) {s : ℝ} (hs : 0 < s) (d : ℝ) :
    (s ^ (d/k)) ^ k = s ^ d := by
  have hc : 0 < (k:ℝ) := by exact_mod_cast hk
  rw [← Real.rpow_mul_natCast hs.le,div_mul_cancel₀ _ hc.ne']

theorem support_scale (hk : 1 ≤ k) {m t c : ℝ} (hp : 0 < u y) (hv : 0 < v y)
    (ht : t^k * m = rhs k q φ y (v y) / c) :
    (support u y ^ ((q-1)/k) * (t / support v y ^ ((q-1)/k)))^k * m =
      rhs k q φ y (u y) / c := by
  have hw := w_pos y
  have hs : 0 < (v y / w y) ^ (q-1) := by positivity
  rw [mul_pow,div_pow,root_power hk (show 0 < support u y from div_pos hp hw),
    root_power hk (show 0 < support v y from div_pos hv hw),mul_assoc,div_mul_eq_mul_div,ht]
  unfold rhs support
  field_simp

/-- The trace of the linearization of the kth root is at least the kth root of
the binomial coefficient. The inequality is homogeneous in the Hessian. -/
theorem root_trace (hk : 1 ≤ k) (hkn : k ≤ n) (hh : H.PosDef) (hp : P.PosDef) :
    (n.choose k:ℝ) ^ (1 / (k:ℝ)) ≤
      ((n.choose k:ℝ) * md k H P / P.det) ^ (1 / (k:ℝ)) * slot k H P P / md k H P := by
  have ha := md_pos hh hp k
  have hb : 0 < (n.choose k:ℝ) := by exact_mod_cast Nat.choose_pos hkn
  have hd := hp.det_pos
  have hs : 0 < slot k H P P := by
    rw [slot_right hk hkn]
    exact md_pos hh hp _
  apply le_of_pow_le_pow_left₀ (by omega : k ≠ 0) (by positivity)
  rw [div_pow,mul_pow,root_power hk hb,root_power hk (by positivity),Real.rpow_one,Real.rpow_one]
  rw [div_mul_eq_mul_div,le_div_iff₀ (pow_pos ha _),le_div_iff₀ hd]
  have h := slot_power hk hkn hh hp hp
  rw [md_self] at h
  have he : md k H P ^ k = md k H P * md k H P ^ (k-1) := by
    rw [← pow_succ',Nat.sub_add_cancel hk]
  rw [he]
  linarith only [mul_le_mul_of_nonneg_left h (mul_pos hb ha).le]

theorem trace_bound (hk : 1 ≤ k) (hkn : k ≤ n) (hh : H.PosDef) (hp : P.PosDef)
    (hc : 1 ≤ c) (hs : md k H P ≤ c * P.det) :
    md k H P ≤ c * slot k H P P := by
  have ha := md_pos hh hp k
  have hb : 0 < (n.choose k:ℝ) := by exact_mod_cast Nat.choose_pos hkn
  have hd := hp.det_pos
  have h₀ := zero_lt_one.trans_le hc
  have h₁ := slot_nn hh.posSemidef hp.posSemidef hp.posSemidef k
  have h₂ : ((n.choose k:ℝ) * md k H P / P.det) ^ (1 / (k:ℝ)) ≤
      (n.choose k:ℝ) ^ (1 / (k:ℝ)) * c := by
    apply le_of_pow_le_pow_left₀ (by omega : k ≠ 0) (by positivity)
    rw [mul_pow,root_power hk hb,root_power hk (by positivity),Real.rpow_one,Real.rpow_one,
      mul_div_assoc]
    exact mul_le_mul_of_nonneg_left (((div_le_iff₀ hd).mpr hs).trans
      (by simpa using pow_le_pow_right₀ hc hk)) hb.le
  apply le_of_mul_le_mul_left _ (Real.rpow_pos_of_pos hb (1 / (k:ℝ)))
  rw [← mul_assoc]
  exact ((le_div_iff₀ ha).mp (root_trace hk hkn hh hp)).trans
    (mul_le_mul_of_nonneg_right h₂ h₁)

/-- The matrix of the reference Hessian in the chart centered at the normal indexed by x. -/
def W (x : E n) := Hess (pull x w)

theorem W_zero (x : E n) : W x 0 = Hess w x := Hess_pull_zero (w_cd2 x)

theorem W_cd (x : E n) : ContDiffAt ℝ 2 (W x) 0 :=
  cd4_Hess (pull_cd0 (w_cd4 x))

theorem first_W (x b : E n) : fderiv ℝ (W x) 0 b = 0 := by
  have hh := pull_cd0 (w_cd3 x)
  apply diag_ext (D_Hess_symm hh b) isHermitian_zero
  intro a
  let f := pull x w
  let g := fun z => D2 f z a a
  let h := fun z => fderiv ℝ f z a
  have hf := pull_cd0 (w_cd2 x)
  have hg := D2_diff_pair hh a a
  have hd : DifferentiableAt ℝ h 0 :=
    (cd2_diffD hf).clm_apply (differentiableAt_const _)
  have he : (fun z => f z * g z + h z * h z) =ᶠ[𝓝 0] fun _ => w x * D2 w x a a :=
    (factor_pos x).mono fun _ hz => by simpa only [sq] using pull_w_Hess hz a
  have hp := congrArg (fun L : E n →L[ℝ] ℝ => L b) he.fderiv_eq
  change fderiv ℝ ((f*g)+(h*h)) 0 b = _ at hp
  rw [fderiv_add ((cd2_diff hf).mul hg) (hd.mul hd),fderiv_mul (cd2_diff hf) hg,
    fderiv_mul hd hd,fderiv_fun_const] at hp
  simp [f,h,D_pull_w_zero] at hp
  rw [form_D_Hess hh,← D_pair hh]
  simpa [form] using (hp.resolve_left (w_pos x).ne')

theorem second_W (x b : E n) :
    D2V (W x) 0 b b = -(1/w x) • (form (Hess w x) b b • Hess w x +
      symOuter (act (Hess w x) b) (act (Hess w x) b)) := by
  have hh := pull_cd0 (w_cd4 x)
  have hP := (Hess_w_pos x).isHermitian
  rw [W,Hess_commute hh]
  apply diag_ext (isHermitian_hessianMatrix (cd4_pair hh b b))
    (((hP.smul (star_trivial _)).add (symOuter_symm _ _)).smul (star_trivial _))
  intro a
  let f := pull x w
  let g := fun z => D2 f z b b
  let h := fun z => fderiv ℝ f z b
  have hf := pull_cd0 (w_cd2 x)
  have hg := cd4_pair hh b b
  have hd : ContDiffAt ℝ 2 h 0 :=
    (hh.fderiv_right (m:=2) (by norm_num)).clm_apply contDiffAt_const
  have he : (fun z => f z * g z + h z * h z) =ᶠ[𝓝 0] fun _ => w x * D2 w x b b :=
    (factor_pos x).mono fun _ hz => by simpa only [sq] using pull_w_Hess hz b
  have hp := congrArg (fun L : Bil n => L a a) (D2V_congr he)
  change D2 ((fun z => f z * g z) + (fun z => h z * h z)) 0 a a = D2 (fun _ => _) 0 a a at hp
  have hd' : fderiv ℝ h 0 a = D2 w x a b := by
    unfold h f
    rw [fderiv_clm_apply (cd2_diffD hf) (differentiableAt_const _)]
    simp [show fderiv ℝ (fderiv ℝ (pull x w)) 0 = D2 w x from D2_pull_zero (w_cd2 _)]
  rw [D2_add (hf.mul hg) (hd.mul hd)] at hp
  change D2 (fun z => f z * g z) 0 a a + D2 (fun z => h z * h z) 0 a a = _ at hp
  rw [D2_mul hf hg,D2_mul hd hd,hd'] at hp
  have hzero : D2 (fun _ : E n => w x * D2 w x b b) 0 = 0 := by simp [D2]
  simp [hzero,f,h,D_pull_w_zero,D2_pull_zero (w_cd2 x)] at hp
  rw [form_Hess hg,form_smul,form_add,form_smul,symOuter,form_add,outer_form,inner_act,
    symm_form hP b a,form_Hess (w_cd2 x),form_Hess (w_cd2 x),form_Hess (w_cd2 x)]
  have := w_pos x
  field_simp
  linarith only [hp]

theorem jet_prod {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {f g : ℝ → X} {a b c d : X} (hf : Jet f a b) (hg : Jet g c d) :
    Jet (fun t => (f t,g t)) (a,c) (b,d) :=
  Jet.of_derivs (l:=fun t => (deriv f t,deriv g t)) ((hf.diff.and hg.diff).mono fun _ ht =>
    ht.1.hasDerivAt.prodMk ht.2.hasDerivAt) (by rw [hf.first.deriv,hg.first.deriv])
    (hf.second.prodMk hg.second)

/-- At the center, the two Hessians differ by the variation of the metric. -/
theorem metric_correction (x : E n) {F : E n → Mat n} (hf : ContDiffAt ℝ 2 F 0)
    {G : Mat n × Mat n → ℝ} (hg : ContDiffAt ℝ 2 G (F 0,Hess w x)) (b : E n) :
    D2 (fun z => G (F z,W x z)) 0 b b =
      D2 (fun z => G (F z,Hess w x)) 0 b b +
      fderiv ℝ G (F 0,Hess w x) (0,D2V (W x) 0 b b) := by
  have h₁ := jet_prod (Jet.along hf b) (Jet.along (W_cd x) b)
  have h₂ := jet_prod (Jet.along hf b) (Jet.const (Hess w x))
  erw [first_W x b] at h₁
  have hg' : ContDiffAt ℝ 2 G (F 0,W x 0) := by rwa [W_zero]
  have ha := h₁.comp (g:=G) (by simpa using hg')
  have hb := h₂.comp (g:=G) (by simpa using hg)
  simp only [zero_smul,add_zero,W_zero] at ha hb
  have h₃ := (Jet.along (hg'.comp 0 (hf.prodMk (W_cd x))) b).unique ha
  have h₄ := (Jet.along (hg.comp 0 (hf.prodMk contDiffAt_const)) b).unique hb
  change DD _ 0 b b = DD _ 0 b b + _
  erw [h₃,h₄,add_assoc,← map_add]
  simp [DD,D2V]

theorem md_metric (hkn : k ≤ n) (H P Y : Mat n) :
    fderiv ℝ (fun d : Mat n × Mat n => md k d.1 d.2) (H,P) (0,Y) =
      ((n-k:ℕ):ℝ) * slot (n-k) P H Y := by
  have hc : ContDiffAt ℝ 2 (fun d : Mat n × Mat n => md k d.1 d.2) (H,P) :=
    md_cd contDiffAt_fst contDiffAt_snd k
  have hd := (Jet.along hc (0,Y)).first
  have he := md_hasDeriv hkn (hasDerivAt_const (0:ℝ) H) (Jet.line P Y).first
  simp only [zero_smul,add_zero,map_zero,mul_zero,zero_add] at he
  exact hd.unique (he.congr_of_eventuallyEq (Eventually.of_forall fun t => by simp))

theorem tr_mixed_outer (hn : 1 ≤ n) (hp : P.PosDef) (y b : E n) :
    tr P (symOuter y (act P b)) = 2 * ⟪y,b⟫ := by
  have hd := md_outer (Nat.le_refl n) hp.isHermitian hp.isHermitian b y
  have hs : slot n P P = slot 1 P P := by
    ext1 C
    rw [slot_apply hn,slot_apply hn,copies_self,copies_self]
  rw [Nat.sub_self,Nat.cast_zero,zero_mul,add_zero,md_self,hs,slot_one hn] at hd
  rw [tr_eq hn,show symOuter y (act P b) = symOuter (act P b) y from add_comm _ _,
    hd,mul_div_cancel_right₀ _ hp.det_pos.ne']

theorem metric_log (hn : 1 ≤ n) (hp : P.PosDef) (H Y : Mat n) :
    fderiv ℝ (fun d : Mat n × Mat n => tr d.2 d.1) (H,P) (0,Y) =
      (n:ℝ) * (((n-1:ℕ):ℝ) * slot (n-1) P H Y - md 1 H P * tr P Y) / P.det := by
  let m := fun k (d : Mat n × Mat n) => md k d.1 d.2
  have hc (j) : ContDiffAt ℝ 2 (m j) (H,P) := md_cd contDiffAt_fst contDiffAt_snd j
  have he : (fun d : Mat n × Mat n => tr d.2 d.1) = fun d => n * m 1 d / m 0 d := by
    funext d; simp [tr_eq hn,m]
  have h₀ : m 0 (H,P) ≠ 0 := by simp [m,hp.det_pos.ne']
  have h₁ : slot n P H Y = md 1 Y P := by
    rw [slot_apply hn,copies_full,← slot_one hn P,slot_apply hn,copies_self]
  have hg : ContDiffAt ℝ 2 (fun d => n * m 1 d / m 0 d) (H,P) :=
    (contDiffAt_const.mul (hc 1)).div (hc 0) h₀
  have h := (Jet.along hg (0,Y)).first.unique (((Jet.along (hc 1) (0,Y)).first.const_mul
    (n:ℝ)).div (Jet.along (hc 0) (0,Y)).first (by simpa using h₀))
  erw [he,h]
  unfold m
  erw [md_metric hn H P Y,md_metric (Nat.zero_le n) H P Y]
  simp only [zero_smul,add_zero,md_zero,Nat.sub_zero,h₁,tr_eq hn]
  have := hp.det_pos
  field_simp

theorem metric_log_diag (hn : 1 ≤ n) (hp : P.PosDef) (hh : H.IsHermitian) (b : E n) :
    fderiv ℝ (fun d : Mat n × Mat n => tr d.2 d.1) (H,P)
      (0,form P b b • P + symOuter (act P b) (act P b)) =
      -(form P b b * tr P H + 2 * form H b b) := by
  let Y := symOuter (act P b) (act P b)
  have he := md_outer hn hh hp.isHermitian b (act P b)
  rw [Nat.cast_one,one_mul,slot_one hn,inner_act] at he
  have hc := tr_mixed_outer hn hp (act H b) b
  rw [tr_eq hn,inner_act,div_eq_iff hp.det_pos.ne'] at hc
  have ht : ((n-1:ℕ):ℝ) * slot (n-1) P H P = ((n-1:ℕ):ℝ) * md 1 H P := by
    rcases hn.eq_or_lt with h|h
    · simp [← h]
    rw [slot_left (by omega) (by omega),← md_rev _ _ hn]
  rw [metric_log hn hp,map_add,map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul,
    tr_self hn hp,tr_mixed_outer hn hp,inner_act,tr_eq hn]
  rw [Nat.cast_sub hn,Nat.cast_one] at ht he ⊢
  have := hp.det_pos
  field_simp
  linarith only [hc,congrArg (fun t => (n:ℝ)*t) he,congrArg (fun t => (n:ℝ)*form P b b*t) ht]

theorem tr_cd (hn : 1 ≤ n) (hp : P.PosDef) (H : Mat n) :
    ContDiffAt ℝ 2 (fun d : Mat n × Mat n => tr d.2 d.1) (H,P) := by
  simp_rw [tr_eq hn]
  exact (contDiffAt_const.mul (md_cd contDiffAt_fst contDiffAt_snd _)).div
    (by simpa only [md_zero] using (md_cd (x:=(H,P)) (m:=2) contDiffAt_fst contDiffAt_snd 0))
    hp.det_pos.ne'

theorem center_correction (hn : 1 ≤ n) (hh : H.IsHermitian) (x b : E n) :
    fderiv ℝ (fun d : Mat n × Mat n => tr d.2 d.1) (H,Hess w x)
      (0,D2V (W x) 0 b b) =
      (form (Hess w x) b b * tr (Hess w x) H + 2 * form H b b) / w x := by
  rw [second_W]
  have hs (r : ℝ) (Y : Mat n) : ((0:Mat n),r • Y) = r • ((0:Mat n),Y) := by simp
  rw [hs,map_smul,smul_eq_mul,metric_log_diag hn (Hess_w_pos x) hh]
  ring

theorem W_trace (hn : 1 ≤ n) (x : E n) :
    Hess (fun z => tr (Hess w x) (W x z)) 0 = (-((n+2)/w x)) • Hess w x := by
  have hh : ContDiffAt ℝ 2 (fun z => tr (Hess w x) (W x z)) 0 :=
    (tr _).contDiff.contDiffAt.comp 0 (W_cd x)
  refine diag_ext (isHermitian_hessianMatrix hh)
    ((Hess_w_pos x).isHermitian.smul (star_trivial _)) fun b => ?_
  rw [form_Hess hh,form_smul]
  change D2V _ 0 b b = _
  erw [D2_linear (tr (Hess w x)) (W_cd x) b b,second_W,map_smul,map_add,map_smul,smul_eq_mul,smul_eq_mul,
    tr_self hn (Hess_w_pos x),tr_mixed_outer hn (Hess_w_pos x),inner_act]
  ring

def normalizedRoot (k : ℕ) (m : ℝ) (d : Mat n × Mat n) :=
  m * (md k d.1 d.2 / m) ^ (1 / (k:ℝ))

theorem normalized_cd (h : 0 < md k H P) :
    ContDiffAt ℝ 2 (normalizedRoot k (md k H P)) (H,P) :=
  contDiffAt_const.mul (((md_cd contDiffAt_fst contDiffAt_snd k).div contDiffAt_const h.ne').rpow_const_of_ne
    (div_pos h h).ne')

theorem normalized_deriv (hkn : k ≤ n) (h : 0 < md k H P) (Y : Mat n) :
    fderiv ℝ (normalizedRoot k (md k H P)) (H,P) (0,Y) =
      ((n-k:ℕ):ℝ) / k * slot (n-k) P H Y := by
  let m := md k H P
  have hc : ContDiffAt ℝ 2 (fun d : Mat n × Mat n => md k d.1 d.2) (H,P) :=
    md_cd contDiffAt_fst contDiffAt_snd k
  have hd := ((Jet.along hc (0,Y)).first.div_const m).rpow_const (p:=1/(k:ℝ))
    (Or.inl (by simp [m,h.ne']))
  have he := (Jet.along (normalized_cd h) (0,Y)).first.unique (hd.const_mul m)
  simp only [zero_smul,add_zero] at he
  erw [he,md_metric hkn]
  unfold m
  rw [div_self h.ne',Real.one_rpow]
  field_simp

/-- Concavity of the kth root of the mixed discriminant, with the variation
of the metric included in the second derivative. -/
theorem root_compare (hu : Cap R u) (hx : ‖x‖ < R) (hc : ContDiffAt ℝ 4 u x)
    (hk : 1 ≤ k) (hkn : k ≤ n) (b : E n) :
    D2 (fun z => normalizedRoot k (area k u x) (Hess (pull x u) z,W x z)) 0 b b ≤
      D2 (linearArea k u x) 0 b b + ((n-k:ℕ):ℝ) / k *
        D2 (fun z => slot (n-k) (Hess w x) (Hess u x) (W x z)) 0 b b := by
  let F := Hess (pull x u)
  have hm := mem_disk.mpr hx.le
  have ha := area_pos hu k hm
  have hf : ContDiffAt ℝ 2 F 0 := cd4_Hess (pull_cd0 hc)
  have he : F 0 = Hess u x := Hess_pull_zero (hu.reg _ hm)
  have hg : ContDiffAt ℝ 2 (normalizedRoot k (area k u x)) (F 0,Hess w x) := by
    rw [he]; exact normalized_cd ha
  have h := metric_correction x hf hg b
  rw [he] at h
  erw [normalized_deriv hkn (show 0 < md k (Hess u x) (Hess w x) from ha)] at h
  change D2 (fun z => normalizedRoot k (area k u x) (F z,W x z)) 0 b b ≤ _
  rw [h]
  erw [D2_linear (slot (n-k) (Hess w x) (Hess u x)) (W_cd x) b b]
  apply add_le_add_left
  apply local_second (hg.comp 0 (hf.prodMk contDiffAt_const)) (linearArea_cd hc k)
  · change normalizedRoot k (area k u x) (F 0,Hess w x) = _
    rw [he,linearArea_zero (hu.reg _ hm) hk hkn,normalizedRoot]
    change area k u x * (area k u x / area k u x) ^ _ = _
    rw [div_self ha.ne',Real.one_rpow,mul_one]
  filter_upwards [recenter_mem hx,factor_pos x] with z hz ht
  have h₁ := hu.Hess_posDef hm
  have h₂ := Hess_w_pos x
  have h₃ : (F z).PosDef := pull_pos ht (hu.reg _ hz) (hu.pos _ hz)
  have h₄ := md_pos h₃ h₂ k
  apply le_of_pow_le_pow_left₀ (by omega : k ≠ 0)
    (slot_nn h₁.posSemidef h₂.posSemidef h₃.posSemidef k)
  change (area k u x * (md k (F z) (Hess w x) / area k u x) ^ (1 / (k:ℝ)))^k ≤ _
  rw [mul_pow,root_power hk (div_pos h₄ ha),Real.rpow_one,show area k u x ^ k =
    area k u x ^ (k-1) * area k u x by rw [← pow_succ,Nat.sub_add_cancel hk],
    mul_assoc,mul_div_cancel₀ _ ha.ne']
  exact slot_power hk hkn h₁ h₂ h₃

end CapillaryLp.TraceEstimate
