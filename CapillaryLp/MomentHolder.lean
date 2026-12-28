import CapillaryLp.DiskMoments

/-! # Hölder's inequality for the moments of the spherical support -/
noncomputable section

open Set Metric MeasureTheory Filter
open scoped RealInnerProductSpace ContDiff

namespace CapillaryLp

variable {n k : ℕ} {R Q a b C X Y A : ℝ} {u φ f g : E n → ℝ}

def sphericalMass (n : ℕ) (R : ℝ) :=
  ∫ x in disk n R, sphericalDensity x

theorem sphericalMass_nonneg (n : ℕ) (R : ℝ) : 0 ≤ sphericalMass n R :=
  setIntegral_nonneg measurableSet_closedBall (fun x _ => (sphericalDensity_pos x).le)

theorem supportMoment_zero (R : ℝ) (u : E n → ℝ) :
    supportMoment R u 0 = sphericalMass n R := by
  simp [supportMoment,sphericalMass]

private theorem disk_memLp (hf : ContinuousOn f (disk n R)) (hp : Positive R f) (p : ℝ) :
    MemLp f (ENNReal.ofReal p) (volume.restrict (disk n R)) := by
  have : IsFiniteMeasure (volume.restrict (disk n R)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact (disk_compact n R).measure_lt_top⟩
  obtain ⟨B,_,hb⟩ := cont_bounded hf
  exact memLp_of_bounded (a:=0) (b:=B) ((ae_restrict_iff' measurableSet_closedBall).mpr
    (Eventually.of_forall (fun x hx => ⟨(hp x hx).le,hb x hx⟩)))
    (hf.aestronglyMeasurable measurableSet_closedBall) _

/-- Hölder's inequality with exponents a/b and a/(a-b). -/
theorem Solves.moment_holder (hu : Solves R k Q φ u) (hb : 0 < b) (ha : b < a) :
    supportMoment R u b ≤
      supportMoment R u a ^ (b/a) * sphericalMass n R ^ ((a-b)/a) := by
  have hc := hb.trans ha
  have hd := sub_pos.mpr ha
  have he : b/a + (a-b)/a = 1 := by rw [← add_div,add_sub_cancel,div_self hc.ne']
  have hpq : (a/b).HolderConjugate (a/(a-b)) :=
    Real.holderConjugate_iff.mpr ⟨(one_lt_div hb).mpr ha,by rw [inv_div,inv_div,he]⟩
  let f (x : E n) := sphericalDensity x ^ (b/a) * support u x ^ b
  let g (x : E n) := sphericalDensity x ^ ((a-b)/a)
  have hf : ContinuousOn f (disk n R) :=
    ((sphericalDensity_cont n R).rpow_const (fun x _ => Or.inl (sphericalDensity_pos x).ne')).mul
      ((support_cont hu.cap.reg).rpow_const (fun x hx => Or.inl (support_pos hu.pos x hx).ne'))
  have hg : ContinuousOn g (disk n R) :=
    (sphericalDensity_cont n R).rpow_const (fun x _ => Or.inl (sphericalDensity_pos x).ne')
  have hf' : Positive R f := fun x hx => mul_pos (Real.rpow_pos_of_pos (sphericalDensity_pos x) _)
    (Real.rpow_pos_of_pos (support_pos hu.pos x hx) _)
  have hg' : Positive R g := fun x _ => Real.rpow_pos_of_pos (sphericalDensity_pos x) _
  have hh := integral_mul_le_Lp_mul_Lq_of_nonneg hpq
    ((ae_restrict_iff' measurableSet_closedBall).mpr (Eventually.of_forall
      (fun x hx => (hf' x hx).le))) ((ae_restrict_iff' measurableSet_closedBall).mpr
        (Eventually.of_forall (fun x hx => (hg' x hx).le)))
    (disk_memLp hf hf' _) (disk_memLp hg hg' _)
  have h₁ : (∫ x in disk n R, f x * g x) = supportMoment R u b := by
    refine setIntegral_congr_fun measurableSet_closedBall fun x _ => ?_
    unfold f g; rw [mul_right_comm,← Real.rpow_add (sphericalDensity_pos x),he,Real.rpow_one]
  have h₂ : (∫ x in disk n R, f x ^ (a/b)) = supportMoment R u a := by
    refine setIntegral_congr_fun measurableSet_closedBall fun x hx => ?_
    have h := sphericalDensity_pos x
    have hs := support_pos hu.pos x hx
    unfold f; rw [Real.mul_rpow (by positivity) (by positivity),← Real.rpow_mul h.le,
      ← Real.rpow_mul hs.le,mul_div_cancel₀ _ hb.ne',div_mul_div_cancel₀ hc.ne',
      div_self hb.ne',Real.rpow_one]
  have h₃ : (∫ x in disk n R, g x ^ (a/(a-b))) = sphericalMass n R := by
    refine setIntegral_congr_fun measurableSet_closedBall fun x _ => ?_
    unfold g; rw [← Real.rpow_mul (sphericalDensity_pos x).le,div_mul_div_cancel₀ hc.ne',
      div_self hd.ne',Real.rpow_one]
  rwa [h₁,h₂,h₃,one_div,one_div,inv_div,inv_div] at hh

theorem bound_lower_moment (hb : 0 < b) (ha : b < a)
    (hc : 0 < C) (hx : 0 ≤ X) (hy : 0 ≤ Y) (hz : 0 ≤ A)
    (hh : A ≤ X ^ (b/a) * Y ^ ((a-b)/a)) (hm : X ≤ C * A) :
    A ≤ Y * C ^ (b/(a-b)) := by
  rcases hz.eq_or_lt with h|h
  · rw [← h]; positivity
  have hp := hb.trans ha
  have hd := sub_pos.mpr ha
  have hh' := hh.trans (mul_le_mul_of_nonneg_right
    (Real.rpow_le_rpow hx hm (div_pos hb hp).le) (Real.rpow_nonneg hy _))
  apply (Real.rpow_le_rpow_iff h.le (by positivity) (div_pos hd hp)).mp
  apply le_of_mul_le_mul_left _ (Real.rpow_pos_of_pos h (b/a))
  rw [← Real.rpow_add h,← add_div,add_sub_cancel,div_self hp.ne',Real.rpow_one,
    Real.mul_rpow hy (by positivity),← Real.rpow_mul hc.le,div_mul_div_cancel₀ hd.ne']
  rw [Real.mul_rpow hc.le h.le] at hh'
  exact hh'.trans_eq (by ring)

end CapillaryLp
