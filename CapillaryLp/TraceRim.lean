import CapillaryLp.AdaptedFrame

/-! # The tangential and normal parts of the radial derivative at the rim -/

noncomputable section

open Set Metric Filter Topology Matrix
open scoped RealInnerProductSpace ContDiff Matrix.Norms.Elementwise

namespace CapillaryLp.TraceEstimate

variable {n k : ℕ} {R c : ℝ} {u : E n → ℝ} {x y : E n} {H P Q Y : Mat n}


def normalPart (x : E n) := (1 / (w x^3 * ‖x‖^2)) • outer x x

theorem normal_psd (x : E n) : (normalPart x).PosSemidef := by
  have := w_pos x
  exact (outer_psd _).smul (by positivity)

theorem normal_form (x a : E n) :
    form (normalPart x) a a = ⟪x,a⟫^2 / (w x^3 * ‖x‖^2) := by
  rw [normalPart,form_smul,outer_form]
  ring

theorem conormal_projector (hR : 0 < R) (hx : ‖x‖ = R) (a : E n) :
    form (normalPart x) a a / w x = metric x (mu R x) a ^ 2 := by
  have hw := w_pos x
  rw [normal_form,mu_metric hR,hx]
  field_simp

theorem normal_act (x : E n) : act (Hess w x) x = (1 / w x^3) • x := by
  apply ext_inner_right ℝ
  intro b
  rw [inner_act,form_Hess (w_cd2 x),D2_w,real_inner_self_eq_norm_sq,
    real_inner_smul_left,w_sq]
  ring

theorem principal (hR : 0 < R) (hu : Cap R u) (hx : ‖x‖ = R)
    {r : ℝ} (he : D2 u x x x = r * D2 w x x x) :
    act (Hess u x) x = r • act (Hess w x) x := by
  have hm := mem_disk.mpr hx.le
  apply ext_inner_right ℝ
  intro a
  obtain ⟨b,t,hb,rfl⟩ := split_radial hR hx a
  rw [real_inner_smul_left,inner_act,inner_act,form_Hess (hu.reg _ hm),form_Hess (w_cd2 x),
    map_add,map_add,map_smul,map_smul,hu.reg.symm hm x b,(w_reg _ R).symm hm x b,
    radial_cross hR hu hx hb,w_cross x b hb,he]
  simp [mul_left_comm]

theorem normal_expansion {r : ℝ} (he : act H x = r • act (Hess w x) x)
    (hh : H.IsHermitian) (hx : x ≠ 0) (hkn : k ≤ n) :
    k * r * slot k H (Hess w x) (normalPart x) +
      ((n-k:ℕ):ℝ) * slot (n-k) (Hess w x) H (normalPart x) = md k H (Hess w x) := by
  have h := md_outer hkn hh (Hess_w_pos x).isHermitian x x
  rw [he,symOuter_smul,map_smul,smul_eq_mul,normal_act,symOuter_smul,map_smul,
    map_smul,smul_eq_mul,smul_eq_mul,real_inner_self_eq_norm_sq,symOuter,map_add,map_add] at h
  rw [normalPart,map_smul,map_smul,smul_eq_mul,smul_eq_mul]
  have := w_pos x
  field_simp at h ⊢
  linarith only [h]

theorem normal_first (hn : 1 ≤ n) (H : Mat n) (hx : x ≠ 0) :
    (n:ℝ) * slot 1 H (Hess w x) (normalPart x) = (Hess w x).det := by
  have h := normal_expansion (H:=Hess w x) (r:=1) (by simp) (Hess_w_pos x).isHermitian hx
    (Nat.le_refl n)
  rw [Nat.sub_self,Nat.cast_zero,zero_mul,add_zero,md_self,mul_one,slot_apply hn,copies_self] at h
  rw [slot_one hn,← slot_one hn (Hess w x),slot_apply hn,copies_self]
  exact h

theorem diag_ext (hh : H.IsHermitian) (hp : P.IsHermitian)
    (he : ∀ a, form H a a = form P a a) : H = P := by
  have he' (a b : E n) : form H a b = form P a b := by
    have h := he (a+b)
    have hq (Z : Mat n) (hz : Z.IsHermitian) :
        form Z (a+b) (a+b) = form Z a a + form Z b b + 2 * form Z a b := by
      have hs := symm_form hz b a
      simp only [form,WithLp.ofLp_add,mulVec_add,dotProduct_add,add_dotProduct] at hs ⊢
      linarith only [hs]
    rw [hq H hh,hq P hp] at h
    linarith only [h,he a,he b]
  ext i j
  simpa [form,e,Matrix.mulVec,dotProduct] using he' (e j) (e i)

theorem cross_form (hR : 0 < R) (hx : ‖x‖ = R) (hh : H.IsHermitian)
    (ht : ∀ a, ⟪x,a⟫ = 0 → form H a a = 0) (hr : form H x x = 0) :
    ∃ b, ⟪b,x⟫ = 0 ∧ H = symOuter x b := by
  let b := (1/R^2) • act H x
  have hb : ⟪b,x⟫ = 0 := by
    unfold b
    rw [real_inner_smul_left,inner_act,hr,mul_zero]
  refine ⟨b,hb,diag_ext hh (symOuter_symm _ _) fun a => ?_⟩
  obtain ⟨y,t,hy,rfl⟩ := split_radial hR hx a
  have h₁ : form H (y+t • x) (y+t • x) = 2 * t * form H x y := by
    have ht' := ht y hy
    have he := symm_form hh y x
    simp only [form,WithLp.ofLp_add,WithLp.ofLp_smul,mulVec_add,mulVec_smul,dotProduct_add,
      add_dotProduct,dotProduct_smul,smul_dotProduct,smul_eq_mul] at ht' hr he ⊢
    rw [hr,ht',he]
    ring
  rw [h₁,symOuter,form_add,outer_form,outer_form,inner_add_right,inner_add_right,real_inner_smul_right,
    real_inner_smul_right,real_inner_self_eq_norm_sq,hx,hy,hb]
  unfold b
  rw [real_inner_smul_left,inner_act]
  field_simp
  ring

/-- At the boundary the adapted frame diagonalizes τ. Contract the tangential
identity and the conormal entry with the linearization of each area density. -/
theorem tangent_slots (hR : 0 < R) (hu : Cap R u) (hc : C3 R u) (hx : ‖x‖ = R)
    {r : ℝ} (he : D2 u x x x = r * D2 w x x x) :
    ∃ γ : ℝ, ∀ j, 1 ≤ j → j ≤ n →
      slot j (Hess u x) (Hess w x) (fderiv ℝ (Hess u) x x) =
        γ * slot j (Hess u x) (Hess w x) (normalPart x)
          + (1/w x^2) * r * slot j (Hess u x) (Hess w x) (Hess w x) - area j u x := by
  let V := fderiv ℝ (Hess u) x x + Hess u x - (1/w x^2 * r) • Hess w x
  let γ := form V x x / form (normalPart x) x x
  have hw := w_pos x
  have hm := mem_disk.mpr hx.le
  have hh := (hu.Hess_posDef hm).isHermitian
  have h₀ : 0 < form (normalPart x) x x := by
    rw [normal_form,real_inner_self_eq_norm_sq,hx]
    positivity
  have hv : V.IsHermitian := ((D_Hess_symm (hc _ hm) x).add hh).sub
    ((Hess_w_pos x).isHermitian.smul (by exact star_trivial _))
  have ht (a : E n) (ha : ⟪x,a⟫ = 0) : form (V - γ • normalPart x) a a = 0 := by
    unfold V
    rw [form_sub,form_smul,normal_form,ha,form_sub,form_add,form_smul,form_D_Hess (hc _ hm),
      form_Hess (hu.reg _ hm),form_Hess (w_cd2 x),tangential_component hR hu (hc _ hm) hx ha he]
    simp
  obtain ⟨B⟩ := RankEquation.robin_frame hR hu.reg hu.robin hx
  have hs : (V - γ • normalPart x).IsHermitian :=
    hv.sub ((normal_psd x).isHermitian.smul (show IsSelfAdjoint γ from star_trivial _))
  have hd (i : Option (RankEquation.TangentIndex x)) :
      form (V - γ • normalPart x) (B.dir R i) (B.dir R i) = 0 := by
    cases i with
    | none =>
      have hz : form (V - γ • normalPart x) x x = 0 := by
        unfold γ
        rw [form_sub,form_smul,div_mul_cancel₀ _ h₀.ne',sub_self]
      rw [RankEquation.RimFrame.dir,mu]
      unfold form at hz ⊢
      rw [WithLp.ofLp_smul,mulVec_smul,dotProduct_smul,smul_dotProduct,hz]
      simp
    | some i =>
      apply ht
      rw [RankEquation.RimFrame.dir,real_inner_smul_right,B.tangent,mul_zero]
  refine ⟨γ,fun j hj hj' => ?_⟩
  have hz := B.slot_sum hR hu.reg hu.robin hx hj hj' hs
  simp only [hd,mul_zero,Finset.sum_const_zero] at hz
  unfold V at hz
  rw [map_sub,map_sub,map_add,map_smul,map_smul,slot_left hj hj',smul_eq_mul,
    smul_eq_mul] at hz
  unfold area mixedHess
  linarith only [hz]

theorem metric_derivative (hx : x ≠ 0) :
    fderiv ℝ (Hess w) x x =
      -(‖x‖^2 / w x^2) • Hess w x - (2 * (‖x‖^2 / w x^2)) • normalPart x := by
  refine diag_ext (D_Hess_symm (w_cd3 x) x)
    (((Hess_w_pos x).isHermitian.smul (by exact star_trivial _)).sub ((normal_psd x).isHermitian.smul (by exact star_trivial _))) fun a => ?_
  rw [form_D_Hess (w_cd3 x),form_sub,form_smul,form_smul,form_Hess (w_cd2 x),normal_form]
  have hw := w_pos x
  have he := w_radial_identity x a
  have hf : w x ^3 * D2 w x a a = w x^2 * ‖a‖^2 - ⟪x,a⟫^2 := by
    rw [D2_w,mul_div_cancel₀ _ (by positivity),real_inner_self_eq_norm_sq,pow_two ⟪x,a⟫]
  have h₁ : 2 * (‖x‖^2 / w x^2) * (⟪x,a⟫^2 / (w x^3 * ‖x‖^2)) =
      2 * ⟪x,a⟫^2 / w x ^5 := by field_simp
  rw [h₁]
  field_simp at he ⊢
  linarith only [congrArg (fun t => w x^2 * t) he,congrArg (fun t => ‖x‖^2 * t) hf,
    congrArg (fun t => ⟪x,a⟫^2 * t) (w_sq x)]

end CapillaryLp.TraceEstimate
