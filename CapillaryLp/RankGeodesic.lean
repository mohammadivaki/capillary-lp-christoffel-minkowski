import CapillaryLp.RankRim
import CapillaryLp.RankHopf

/-! # The boundary point lemma along the inward geodesic -/
noncomputable section

open Set Metric Filter Topology
open scoped RealInnerProductSpace ContDiff

namespace CapillaryLp

variable {n : ℕ} {R : ℝ} {u f : E n → ℝ} {x a : E n} {k : ℕ} {d : ℝ}
    {γ v e : ℝ → E n}

namespace RankEquation

theorem hopf_geodesic (h : RankEquation R k d f u) (hx : ‖x‖ = R)
    (hp : ∀ y, ‖y‖ < R → PosAt u y) (hg : InwardGeodesic R x γ v) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ᶠ t in 𝓝[>] 0, ε*t ≤ leastRadius u (γ t) := by
  obtain ⟨A,b,hA,hb,hB⟩ := h.compare_barrier (c := 0) h.radius (by simp)
    (fun y hy => hp y (by simpa using hy))
  have hr : ‖x - 0‖ = R := by simpa
  have hn := barrier_normal hA h.radius hr
  rw [sub_zero] at hn
  let L := fderiv ℝ (barrier A R (0:E n)) x (-mu R x)
  have hL : 0 < L := by
    unfold L
    rw [mu,map_neg,map_smul,smul_eq_mul]
    exact neg_pos.mpr (mul_neg_of_pos_of_neg (div_pos (sq_pos_of_pos (w_pos x)) h.radius) hn)
  have hd : HasDerivAt (barrier A R (0:E n) ∘ γ) L 0 := by
    have hh := (cd2_diff (barrier_cd A R 0 (γ 0))).hasFDerivAt.comp_hasDerivAt 0 hg.velocity.self_of_nhds
    rwa [hg.start,hg.inward] at hh
  have hs := hd.tendsto_slope_zero_right.eventually (lt_mem_nhds (half_lt_self hL))
  refine ⟨b * (L/2),mul_pos hb (half_pos hL),?_⟩
  filter_upwards [self_mem_nhdsWithin,hg.inside,hs,hg.geodesic.filter_mono nhdsWithin_le_nhds]
    with t ht ht' hs' hv
  have hm := mem_disk.mpr ht'.le
  have ht₀ : 0 < t := ht
  change L/2 < t⁻¹ • (barrier A R 0 (γ (0+t)) - barrier A R 0 (γ 0)) at hs'
  rw [zero_add,hg.start,barrier_zero A hr,sub_zero,smul_eq_mul,← div_eq_inv_mul,
    lt_div_iff₀ ht₀] at hs'
  rw [mul_assoc]
  refine (mul_le_mul_of_nonneg_left hs'.le hb.le).trans ?_
  exact (h.leastRadius_lower hm).mpr (hB _ hm)

/-- At a null vector the derivatives of the parallel field cancel in the derivative
of the second fundamental form. -/
theorem parallel_derivative (h : RankEquation R k d f u) (hx : ‖x‖ = R)
    (hg : InwardGeodesic R x γ v) (hp : UnitParallel γ v e) (he : D2 u x (e 0) (e 0) = 0) :
    HasDerivAt (fun t => tau (support u) (γ t) (e t) (e t))
      (D3 u x (-mu R x) (e 0) (e 0) / w x) 0 := by
  have hm := mem_disk.mpr hx.le
  have hu := h.reg.c3 _ hm
  have hq : ∀ a, D2 u x (e 0) a = 0 := by
    have ha := null_act (h.psd hm) (a := e 0) (by rwa [form_Hess (cd3_to2 hu)])
    intro a
    rw [← form_Hess (cd3_to2 hu),← inner_act,ha,inner_zero_left]
  have hv := hg.velocity.self_of_nhds
  have hv' := hp.self_of_nhds.1
  have hc : ContDiffAt ℝ 3 u (γ 0) := by rwa [hg.start]
  have hd := ((cd3_D2 hc).differentiableAt one_ne_zero).hasFDerivAt.comp_hasDerivAt 0 hv
  have hw := (w_diff _).hasFDerivAt.comp_hasDerivAt 0 hv
  have hh := ((hd.clm_apply hv').clm_apply hv').div hw (w_pos _).ne'
  simp only [Function.comp_def,hg.start,hg.inward,
    show ∀ (a b : E n →L[ℝ] ℝ) (c : E n), (a+b) c = a c + b c from fun _ _ _ => rfl,
    show ∀ a, D2 u x a (e 0) = 0 from fun a => (h.reg.c3.c2.symm hm _ _).trans (hq _),
    hq,add_zero,zero_mul,sub_zero] at hh
  have hw' := w_pos x
  rw [show D3 u x (-mu R x) (e 0) (e 0) / w x =
    (D3 u x (-mu R x) (e 0) (e 0) * w x) / w x ^ 2 by field_simp]
  apply hh.congr_of_eventuallyEq
  filter_upwards [hv.continuousAt.eventually (hc.eventually (by simp))] with t ht
  exact tau_support (cd3_to2 ht) _ _

/-- At a zero principal radius the covariant derivative equals the derivative
of the corresponding component in a parallel frame. -/
theorem conormal_null (h : RankEquation R k d f u) (hx : ‖x‖ = R)
    (he : D2 u x a a = 0) :
    tauDerivative (support u) x (mu R x) a = w x / R * D3 u x x a a := by
  have hm := mem_disk.mpr hx.le
  have ha := null_act (h.psd hm) (a := a) (by rwa [form_Hess (h.reg.c3.c2 _ hm)])
  have hz : D2 u x a x = 0 := by
    rw [← form_Hess (h.reg.c3.c2 _ hm),← inner_act,ha,inner_zero_left]
  rw [h.conormal_tensor hx hz,he,mul_zero,add_zero]

theorem parallel_conormal (h : RankEquation R k d f u) (hx : ‖x‖ = R)
    (hg : InwardGeodesic R x γ v) (hp : UnitParallel γ v e) (he : D2 u x (e 0) (e 0) = 0) :
    HasDerivAt (fun t => tau (support u) (γ t) (e t) (e t))
      (-tauDerivative (support u) x (mu R x) (e 0)) 0 := by
  rw [h.conormal_null hx he]
  convert h.parallel_derivative hx hg hp he using 1
  have hw := w_pos x
  have hR := h.radius
  simp [mu]
  field_simp

theorem hopf_contradiction (h : RankEquation R k d f u) (hx : ‖x‖ = R)
    (hi : ∀ y, ‖y‖ < R → PosAt u y) (hg : InwardGeodesic R x γ v)
    (hp : UnitParallel γ v e) (he : D2 u x (e 0) (e 0) = 0)
    (hn : 0 ≤ D3 u x x (e 0) (e 0)) : False := by
  obtain ⟨ε,hε,hl⟩ := h.hopf_geodesic hx hi hg
  have hd := h.parallel_conormal hx hg hp he
  have h₀ : tau (support u) (γ 0) (e 0) (e 0) = 0 := by
    rw [hg.start,tau_support (h.reg.c3.c2 _ (mem_disk.mpr hx.le)),he,zero_div]
  have h₁ : ε ≤ -tauDerivative (support u) x (mu R x) (e 0) := by
    apply ge_of_tendsto hd.tendsto_slope_zero_right
    filter_upwards [self_mem_nhdsWithin,hl,hg.inside,hp.filter_mono nhdsWithin_le_nhds]
      with t ht ht' hγ hpt
    rw [zero_add,h₀,sub_zero,smul_eq_mul,← div_eq_inv_mul,le_div_iff₀ (show 0 < t from ht)]
    exact ht'.trans (h.leastRadius_le (mem_disk.mpr hγ.le) hpt.2)
  apply (hε.trans_le h₁).not_ge
  rw [h.conormal_null hx he]
  exact neg_nonpos.mpr (mul_nonneg (div_nonneg (w_pos x).le h.radius.le) hn)

end RankEquation

end CapillaryLp
