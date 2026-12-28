import CapillaryLp.LLNFormulaTrace
import CapillaryLp.LLNFormulaLinear
import CapillaryLp.Quadratic

/-! # The maximum principle for the auxiliary operators S and T -/

noncomputable section

open Set Metric Filter Topology
open scoped NNReal RealInnerProductSpace ContDiff Matrix.Norms.Elementwise

namespace CapillaryLp.DiskSpace.LLN

variable {n : ℕ} {R N : ℝ} {u v y h : E n → ℝ} {x a : E n}
    {A : E n → DualMat n} {β : E n → E n}

theorem tangentialLap_min (hR : 0 < R) (hu : C2 R u) (hx : ‖x‖ = R)
    (hm : ∀ z, ‖z‖ = R → u x ≤ u z) : 0 ≤ tangentialLap R u x := by
  let p := fun z : E n => (R / ‖z‖) • z
  let v := u ∘ p
  have he (z : E n) (hz : ‖z‖ = R) : p z = z := by simp [p,hz,hR.ne']
  have hv (z : E n) (hz : ‖z‖ = R) : ContDiffAt ℝ 2 v z := by
    have hp : 0 < ‖z‖ := hz.symm ▸ hR
    have hn : ContDiffAt ℝ 2 (fun y : E n => ‖y‖) z :=
      contDiffAt_id.norm ℝ (norm_pos_iff.mp hp)
    have hg : ContDiffAt ℝ 2 p z :=
      (contDiffAt_const.div hn hp.ne').smul contDiffAt_id
    have hf : ContDiffAt ℝ 2 u (p z) := by
      rw [he z hz]
      exact hu _ (mem_disk.mpr hz.le)
    exact hf.comp z hg
  have hh : IsLocalMin v x := by
    filter_upwards [show ∀ᶠ z in 𝓝 x, 0 < ‖z‖ from
      continuous_norm.continuousAt.eventually (lt_mem_nhds (show 0 < ‖x‖ by rwa [hx]))] with z hz
    simp only [v,Function.comp_apply,he x hx]
    apply hm
    unfold p
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (div_pos hR hz),div_mul_cancel₀ _ hz.ne']
  have hl := tangentialLap_zero_rim hR (u:=u-v)
    (fun z hz => (hu _ (mem_disk.mpr hz.le)).sub (hv z hz))
    (fun z hz => by simp [v,he z hz]) hx
  rw [tangentialLap_sub_at R (hu x (mem_disk.mpr hx.le)) (hv x hx),sub_eq_zero] at hl
  rw [hl,tangentialLap,hh.fderiv_eq_zero,show (0 : E n →L[ℝ] ℝ) (outward R x) = 0 from rfl,mul_zero,sub_zero,
    lap,← tangent_trace (outward_unit hR hx)]
  refine Finset.sum_nonneg fun i _ => ?_
  let a := tangent (outward R x) (e i)
  have ht : Tendsto (fun t : ℝ => x + t • a) (𝓝[>] 0) (𝓝 x) := by
    simpa using (line_deriv x a 0).continuousAt.continuousWithinAt (s:=Ioi 0) |>.tendsto
  exact second_nonneg_line (hv x hx) hh.fderiv_eq_zero (ht.eventually hh)

theorem T_nonneg (hR : 0 < R) (hu : C2 R u)
    (hb : ∀ z, ‖z‖ = R → T R u z ≤ 0) (hx : ‖x‖ = R) : 0 ≤ u x := by
  have hm : x ∈ sphere (0:E n) R := mem_sphere_zero_iff_norm.mpr hx
  obtain ⟨z,hz,hmin⟩ := (isCompact_sphere (0:E n) R).exists_isMinOn ⟨x,hm⟩
    (hu.cont.mono sphere_subset_closedBall)
  have hz' := mem_sphere_zero_iff_norm.mp hz
  have hh := tangentialLap_min hR hu hz' (fun y hy => hmin (mem_sphere_zero_iff_norm.mpr hy))
  exact hh.trans ((sub_nonpos.mp (hb z hz')).trans (hmin hm))

theorem T_kernel (hR : 0 < R) (hu : C2 R u)
    (hb : ∀ z, ‖z‖ = R → T R u z = 0) (hx : ‖x‖ = R) : u x = 0 := by
  have hn : C2 R (-u) := fun _ hz => (hu _ hz).neg
  have ha : ∀ z, ‖z‖ = R → T R (-u) z ≤ 0 := by
    intro z hz
    rw [T,tangentialLap_neg,Pi.neg_apply,sub_nonpos,neg_le_neg_iff]
    exact (sub_eq_zero.mp (hb z hz)).symm.le
  exact le_antisymm (neg_nonneg.mp (T_nonneg hR hn ha hx))
    (T_nonneg hR hu (fun z hz => (hb z hz).le) hx)

theorem T_injective (hR : 0 < R) (hu : C2 R u) (hv : C2 R v)
    (hb : ∀ z, ‖z‖ = R → T R u z = T R v z) (hx : ‖x‖ = R) : u x = v x := by
  have h : C2 R (u-v) := fun _ hz => (hu _ hz).sub (hv _ hz)
  apply sub_eq_zero.mp
  refine T_kernel hR h ?_ hx
  intro z hz
  rw [T,tangentialLap_sub hu hv (mem_disk.mpr hz.le),Pi.sub_apply]
  have hi := hb z hz
  unfold T at hi
  linarith only [hi]

theorem S_nonneg (hn : 0 < n) (hR : 0 < R) (hu : C2 R u)
    (hi : ∀ z ∈ disk n R, S₁ u z ≤ 0) (hb : ∀ z, ‖z‖ = R → 0 ≤ S₂ R u z)
    (hx : x ∈ disk n R) : 0 ≤ u x := by
  have ht : Tendsto (fun ε : ℝ => -ε * R - ε * (R^2 / 2)) (𝓝[>] 0) (𝓝 0) := by
    simpa using (show Continuous (fun ε : ℝ => -ε * R - ε * (R^2 / 2)) by
      fun_prop).continuousWithinAt (x:=0) (s:=Ioi 0) |>.tendsto
  apply le_of_tendsto ht
  filter_upwards [self_mem_nhdsWithin] with ε hε
  change 0 < ε at hε
  let v : E n → ℝ := u + (-ε) • quad
  have hv : C2 R v := fun _ hz => (hu _ hz).add (contDiffAt_const.smul (quad_cd2 _))
  obtain ⟨z,hz,hmin⟩ := (disk_compact n R).exists_isMinOn ⟨x,hx⟩ hv.cont
  have he : ‖z‖ = R := by
    refine (mem_disk.mp hz).eq_of_not_lt ?_
    intro h
    have hd := min_stationary hR (hv.diff hz) hz (fun _ hw => hmin hw)
      (fun he => (h.ne he).elim)
    have hh : 0 ≤ lap v z := Finset.sum_nonneg fun i _ =>
      min_second hR (hv _ hz) hz hd (fun _ hw => hmin hw) (e i)
    have hq : lap quad z = (n:ℝ) := by simp [lap,quad_D2,e]
    unfold v at hh
    rw [lap_linear_comb (hu z hz) (quad_cd2 z),hq] at hh
    have hne : 0 < (n:ℝ) := by exact_mod_cast hn
    have hl : lap u z ≤ 0 := hi z hz
    linarith only [hh,hl,mul_pos hε hne]
  have hd := min_radial_nonpos (hv.diff hz) hz (fun _ hw => hmin hw)
  unfold v at hd
  rw [D_linear_comb (hu _ hz) (quad_cd2 z)] at hd
  change fderiv ℝ u z z + -ε * fderiv ℝ quad z z ≤ 0 at hd
  have hq : fderiv ℝ quad z z = R^2 := by
    rw [← inner_gradient_left,quad_grad,id_eq,real_inner_self_eq_norm_sq,he]
  rw [hq] at hd
  have hg := hb z he
  rw [S₂,outward,map_smul,smul_eq_mul] at hg
  have hf : -ε * R ≤ u z := by
    apply le_of_mul_le_mul_left _ hR
    have h := mul_nonneg hR.le hg
    rw [mul_add,← mul_assoc,mul_inv_cancel₀ hR.ne'] at h
    linarith only [h,hd]
  have hh : v z ≤ v x := hmin hx
  simp only [v,Pi.add_apply,Pi.smul_apply,smul_eq_mul,quad,real_inner_self_eq_norm_sq,he] at hh
  linarith only [hh,hf,mul_nonneg hε.le (sq_nonneg ‖x‖)]

theorem S_kernel (hn : 0 < n) (hR : 0 < R) (hu : C2 R u)
    (hi : ∀ z ∈ disk n R, S₁ u z = 0) (hb : ∀ z, ‖z‖ = R → S₂ R u z = 0)
    (hx : x ∈ disk n R) : u x = 0 := by
  have hn' : C2 R (-u) := fun _ hz => (hu _ hz).neg
  have hi' (z : E n) (hz : z ∈ disk n R) : S₁ (-u) z ≤ 0 := by
    have hh : D2 (-u) z = -D2 u z := by
      rw [D2,show fderiv ℝ (-u) = -fderiv ℝ u from funext fun _ => fderiv_neg,fderiv_neg]
    have hl : S₁ (-u) z = -S₁ u z := by simp [S₁,lap,hh]
    rw [hl,hi z hz,neg_zero]
  have hb' (z : E n) (hz : ‖z‖ = R) : 0 ≤ S₂ R (-u) z := by
    have hl : S₂ R (-u) z = -S₂ R u z := by simp [S₂,add_comm]
    rw [hl,hb z hz,neg_zero]
  exact le_antisymm (neg_nonneg.mp (S_nonneg hn hR hn' hi' hb' hx))
    (S_nonneg hn hR hu (fun z hz => (hi z hz).le) (fun z hz => (hb z hz).ge) hx)

theorem S_injective (hn : 0 < n) (hR : 0 < R) (hu : C2 R u) (hv : C2 R v)
    (hi : ∀ z ∈ disk n R, S₁ u z = S₁ v z) (hb : ∀ z, ‖z‖ = R → S₂ R u z = S₂ R v z)
    (hx : x ∈ disk n R) : u x = v x := by
  have h : C2 R (u-v) := fun _ hz => (hu _ hz).sub (hv _ hz)
  apply sub_eq_zero.mp
  refine S_kernel hn hR h ?_ ?_ hx
  · intro z hz
    have he : lap u z = lap v z := hi z hz
    rw [S₁,sub_eq_add_neg,← neg_one_smul ℝ v,lap_linear_comb (hu _ hz) (hv _ hz),he]
    ring
  · intro z hz
    have hm := mem_disk.mpr hz.le
    have he := hb z hz
    unfold S₂ at he
    rw [S₂,fderiv_sub (hu.diff hm) (hv.diff hm)]
    change fderiv ℝ u z (outward R z) - fderiv ℝ v z (outward R z) + (u z - v z) = 0
    linarith only [he]

theorem J_injective (hn : 0 < n) (hR : 0 < R) (hu : C2 R u) (hv : C2 R v)
    (hy : C2 R y) (hh : C2 R h)
    (hi : ∀ z ∈ disk n R, (J R u y z).1 = (J R v h z).1)
    (hb : ∀ z, ‖z‖ = R → (J R u y z).2 = (J R v h z).2) :
    EqOn u v (disk n R) ∧ ∀ z, ‖z‖ = R → y z = h z :=
  ⟨fun _ hx => S_injective hn hR hu hv hi (fun z hz => congrArg Prod.fst (hb z hz)) hx,
   fun _ hz => T_injective hR hy hh (fun z he => congrArg Prod.snd (hb z he)) hz⟩

end CapillaryLp.DiskSpace.LLN
