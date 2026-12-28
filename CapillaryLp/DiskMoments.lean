import CapillaryLp.MomentExponents
import CapillaryLp.TranslatedCap

/-! # The integral estimate in Lemma 3.1 in the affine chart -/
noncomputable section

open Set Metric MeasureTheory
open scoped RealInnerProductSpace ContDiff

namespace CapillaryLp

variable {n k : ℕ} {R l H Q : ℝ} {u φ : E n → ℝ} {x : E n}

open Wide

/-- The moment of the spherical support, with the spherical area element. -/
def supportMoment (R : ℝ) (u : E n → ℝ) (a : ℝ) :=
  ∫ x in disk n R, sphericalDensity x * support u x ^ a

theorem Solves.moment_cont (hu : Solves R k Q φ u) (a : ℝ) :
    ContinuousOn (fun x => sphericalDensity x * support u x ^ a) (disk n R) :=
  (sphericalDensity_cont n R).mul ((support_cont hu.cap.reg).rpow_const
    (fun _ hx => Or.inl (support_pos hu.pos _ hx).ne'))

theorem supportMoment_nonneg (hu : Positive R u) (a : ℝ) :
    0 ≤ supportMoment R u a :=
  setIntegral_nonneg measurableSet_closedBall (fun x hx =>
    (mul_pos (sphericalDensity_pos x) (Real.rpow_pos_of_pos (support_pos hu _ hx) a)).le)

theorem Solves.normalized_area (hu : Solves R k Q φ u) (hkn : k ≤ n)
    (hx : x ∈ disk n R) :
    area k u x / (Hess w x).det = support u x ^ (Q-1) * (φ x / n.choose k) := by
  have hc : 0 < (n.choose k:ℝ) := by exact_mod_cast Nat.choose_pos hkn
  rw [← mul_div_assoc,← hu.eqn _ hx,sigma]
  field_simp

theorem Solves.moment_lower (hu : Solves R k Q φ u) (hk : 1 ≤ k) (hkn : k ≤ n)
    (hl : 0 < l) (hφ : Between R l H φ) (hx : x ∈ disk n R) :
    (l / (n.choose k:ℝ)) ^ fraction k * (sphericalDensity x * support u x ^ alpha k Q) ≤
      u x * area (k-1) u x := by
  have hc : 0 < (n.choose k:ℝ) := by exact_mod_cast Nat.choose_pos hkn
  have hd := (Hess_w_pos x).det_pos
  have hs := support_pos hu.pos _ hx
  have hm : (area k u x / (Hess w x).det) ^ fraction k ≤
      area (k-1) u x / (Hess w x).det :=
    normalized_maclaurin (hu.cap.Hess_posDef hx) (Hess_w_pos x) hk hkn
  have h₀ : (support u x ^ (Q-1) * (l / n.choose k)) ^ fraction k ≤
      area (k-1) u x / (Hess w x).det := by
    rw [hu.normalized_area hkn hx] at hm
    exact (Real.rpow_le_rpow (by positivity)
      (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (hφ _ hx).1 hc.le)
        (Real.rpow_pos_of_pos hs _).le) (fraction_nonneg k)).trans hm
  rw [Real.mul_rpow (Real.rpow_pos_of_pos hs _).le (by positivity),← Real.rpow_mul hs.le,
    le_div_iff₀ hd] at h₀
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left h₀ (hu.pos _ hx).le)
  rw [alpha,Real.rpow_add hs,Real.rpow_one,mul_comm (fraction k) (Q-1),sphericalDensity,
    ← mul_assoc (w x * _),mul_right_comm (w x) _ (support u x),
    show w x * support u x = u x from congrFun (lift_support u) x]
  ring

theorem Solves.moment_upper (hu : Solves R k Q φ u) (hkn : k ≤ n)
    (hφ : Between R l H φ) (hx : x ∈ disk n R) :
    model R x * area k u x ≤ H / n.choose k * (sphericalDensity x * support u x ^ (Q-1)) := by
  have hc : 0 < (n.choose k:ℝ) := by exact_mod_cast Nat.choose_pos hkn
  have hd := (Hess_w_pos x).det_pos
  have hs := Real.rpow_pos_of_pos (support_pos hu.pos _ hx) (Q-1)
  have he := (div_eq_iff hd.ne').mp (hu.normalized_area hkn hx)
  have hw : model R x ≤ w x := sub_le_self _ (by positivity)
  refine (mul_le_mul_of_nonneg_right hw (area_pos hu.cap k hx).le).trans ?_
  rw [he,sphericalDensity]
  refine le_trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (hφ _ hx).2 hc.le) hs.le)
    hd.le) (w_pos x).le) (le_of_eq ?_)
  ring

/-- Integration by parts with the model support and the Newton–Maclaurin inequality. -/
theorem Solves.moment_comparison (hu : Solves R k Q φ u) (hR : 0 < R)
    (hk : 1 ≤ k) (hkn : k ≤ n) (hl : 0 < l) (hφ : Between R l H φ) :
    (l / (n.choose k:ℝ)) ^ fraction k * supportMoment R u (alpha k Q) ≤
      H / n.choose k * supportMoment R u (Q-1) := by
  have hi := pairing_model (by omega) hR hu.cap hu.pos (show k-1 < n by omega)
  rw [Nat.sub_add_cancel hk] at hi
  have hc := disk_compact n R
  rw [supportMoment,supportMoment,← integral_const_mul,← integral_const_mul]
  refine le_trans ?_ (hi.symm.le.trans ?_)
  · exact setIntegral_mono_on ((continuousOn_const.mul (hu.moment_cont _)).integrableOn_compact hc)
      ((hu.cap.reg.cont.mul (area_cont hu.cap.reg _)).integrableOn_compact hc)
      measurableSet_closedBall (fun _ hx => hu.moment_lower hk hkn hl hφ hx)
  · exact setIntegral_mono_on (((model_cap n R).reg.cont.mul
      (area_cont hu.cap.reg _)).integrableOn_compact hc)
      ((continuousOn_const.mul (hu.moment_cont _)).integrableOn_compact hc)
      measurableSet_closedBall (fun _ hx => hu.moment_upper hkn hφ hx)

end CapillaryLp
