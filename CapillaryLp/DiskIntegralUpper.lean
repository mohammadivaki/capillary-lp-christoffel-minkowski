import CapillaryLp.MomentHolder

/-! # The bound for the maximum in Lemma 3.1 -/
noncomputable section

open Set Metric MeasureTheory
open scoped RealInnerProductSpace ContDiff

namespace CapillaryLp

open Wide

variable {n k : ℕ} {R l H Q p a C A : ℝ} {u φ : E n → ℝ} {x : E n}

theorem Solves.uniform_moments (hu : Solves R k Q φ u) (hk : 1 ≤ k)
    (hp : p < k+1) (hq : Q ∈ Icc 1 p) (hC : 1 ≤ C)
    (hm : supportMoment R u (alpha k Q) ≤ C * supportMoment R u (Q-1)) :
    supportMoment R u (Q-1) ≤ sphericalMass n R * C ^ powerBound k p ∧
      supportMoment R u (alpha k Q) ≤ C * (sphericalMass n R * C ^ powerBound k p) := by
  obtain ⟨_,hg,_,he⟩ := powers hk hp hq
  have hc := zero_lt_one.trans_le hC
  have hy := sphericalMass_nonneg n R
  suffices hh : supportMoment R u (Q-1) ≤ sphericalMass n R * C ^ powerBound k p from
    ⟨hh,hm.trans (mul_le_mul_of_nonneg_left hh hc.le)⟩
  apply le_trans _ (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hC he) hy)
  rcases (sub_nonneg.mpr hq.1).eq_or_lt with hz|hh
  · rw [← hz,supportMoment_zero,zero_div,Real.rpow_zero,mul_one]
  exact bound_lower_moment hh hg hc (supportMoment_nonneg hu.pos _) hy
    (supportMoment_nonneg hu.pos _) (hu.moment_holder hh hg) hm

private theorem rpow_bound_one {x : ℝ} (hx : 0 ≤ x) (h : x ≤ A)
    (ha : 0 ≤ a) (ha' : a ≤ 1) : x ^ a ≤ max 1 A := by
  refine (Real.rpow_le_rpow hx (h.trans (le_max_right 1 _)) ha).trans ?_
  simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le (le_max_left 1 A) ha'

theorem Solves.first_moment (hu : Solves R k Q φ u) (ha : 1 ≤ a)
    (hm : supportMoment R u a ≤ A) :
    supportMoment R u 1 ≤ max 1 A * max 1 (sphericalMass n R) := by
  rcases ha.eq_or_lt with rfl|ha
  · exact (hm.trans (le_max_right _ _)).trans
      (le_mul_of_one_le_right (zero_le_one.trans (le_max_left _ _)) (le_max_left _ _))
  have hp := zero_lt_one.trans ha
  have hd := sub_pos.mpr ha
  exact (hu.moment_holder zero_lt_one ha).trans
    (mul_le_mul (rpow_bound_one (supportMoment_nonneg hu.pos _) hm (by positivity)
      (div_le_one_of_le₀ ha.le hp.le))
      (rpow_bound_one (sphericalMass_nonneg _ _) le_rfl (by positivity)
        (div_le_one_of_le₀ (sub_le_self _ zero_le_one) hp.le))
      (Real.rpow_nonneg (sphericalMass_nonneg _ _) _) (zero_le_one.trans (le_max_left _ _)))

theorem uniform_first_moment (hR : 0 < R) (hk : 1 ≤ k) (hkn : k ≤ n) (hp : p < k+1)
    (hl : 0 < l) (H : ℝ) :
    ∃ B : ℝ, ∀ (u φ : E n → ℝ) (Q : ℝ), Solves R k Q φ u → Between R l H φ →
      Q ∈ Icc 1 p → supportMoment R u 1 ≤ B := by
  let C := max 1 ((H / n.choose k) / (l / (n.choose k:ℝ)) ^ fraction k)
  have hc : 0 < (n.choose k:ℝ) := by exact_mod_cast Nat.choose_pos hkn
  refine ⟨max 1 (C * (sphericalMass n R * C ^ powerBound k p)) * max 1 (sphericalMass n R),?_⟩
  intro u φ Q hu hφ hq
  have he : supportMoment R u (alpha k Q) ≤ C * supportMoment R u (Q-1) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_right _ _)
      (supportMoment_nonneg hu.pos _))
    rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity),mul_comm]
    exact hu.moment_comparison hR hk hkn hl hφ
  exact hu.first_moment (powers hk hp hq).1 (hu.uniform_moments hk hp hq (le_max_left _ _) he).2

theorem affine_max_from_integral (hn : 0 < n) (hR : 0 < R) :
    ∃ c > 0, ∀ {u : E n → ℝ}, Cap R u → Positive R u →
      ∀ x ∈ disk n R, u x ≤ supportMoment R u 1 / c := by
  obtain ⟨d,hd,_,he⟩ := cont_lower hR (det_w_cont n R) (fun x _ => (Hess_w_pos x).det_pos)
  have hv := ballVol_pos n (show 0 < R/8 by positivity)
  have hc : 0 < ballVol n (R/8) * (d/4) := by positivity
  refine ⟨_,hc,?_⟩
  intro u hu hp y hy
  obtain ⟨x,hx,hm⟩ := hu.norm_max hR
  refine (hm y hy).trans ((le_div_iff₀ hc).mpr ?_)
  have ht : supportMoment R u 1 = ∫ z in disk n R, u z * (Hess w z).det := by
    refine setIntegral_congr_fun measurableSet_closedBall fun z _ => ?_
    rw [Real.rpow_one,sphericalDensity,support]
    field_simp [(w_pos z).ne']
  rw [ht,show u x * (ballVol n (R/8) * (d/4)) = ballVol n (R/8) * (u x/4 * d) by ring]
  refine integral_lower (hu.reg.cont.mul (det_w_cont n R))
    (fun z hz => (mul_pos (hp _ hz) (Hess_w_pos z).det_pos).le)
    ((patch_subset hx).trans (half_subset n hR)) ?_
  intro z hz
  have hz' := half_subset n hR (patch_subset hx hz)
  exact mul_le_mul (hu.patch hn hR hx hm hz) (he _ hz') hd.le (hp _ hz').le

theorem lemma_3_1_integral (hR : 0 < R) (hk : 1 ≤ k) (hkn : k ≤ n) (hp : p < k+1)
    (hl : 0 < l) (H : ℝ) :
    ∃ M : ℝ, 1 < M ∧ ∀ (u φ : E n → ℝ) (Q : ℝ), Solves R k Q φ u → Between R l H φ →
      Q ∈ Icc 1 p → ∀ x ∈ disk n R, u x ≤ M := by
  obtain ⟨B,hB⟩ := uniform_first_moment hR hk hkn hp hl H
  obtain ⟨c,hc,he⟩ := affine_max_from_integral (n:=n) (by omega) hR
  refine ⟨max 2 (B/c),lt_max_of_lt_left (by norm_num),?_⟩
  intro u φ Q hu hφ hq x hx
  exact ((he hu.cap hu.pos _ hx).trans
    (div_le_div_of_nonneg_right (hB _ _ _ hu hφ hq) hc.le)).trans (le_max_right _ _)

end CapillaryLp
