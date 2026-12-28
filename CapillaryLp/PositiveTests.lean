import CapillaryLp.RobinTests

/-! # Determination of a continuous density by positive capillary supports -/
noncomputable section

open Set Metric Filter Topology
open scoped RealInnerProductSpace ContDiff

namespace CapillaryLp

variable {n : ℕ} {R : ℝ} {u v : E n → ℝ} {x y : E n}

open MeasureTheory ConvexBody Matrix

variable {g f l m U W : E n → ℝ} {a b c t : ℝ} {k : ℕ}

theorem integral_pair_left (hu : ContinuousOn u (disk n R)) (hv : ContinuousOn v (disk n R))
    (hf : ContinuousOn f (disk n R)) (t : ℝ) :
    integralPair R (u+t • v) f = integralPair R u f + t * integralPair R v f := by
  unfold integralPair
  erw [← integral_const_mul,← integral_add ((hu.mul hf).integrableOn_compact (disk_compact _ _))
    (((hv.mul hf).integrableOn_compact (disk_compact _ _)).const_mul t)]
  exact setIntegral_congr_fun (disk_compact n R).measurableSet fun x _ => by
    simp only [Pi.add_apply,Pi.smul_apply,Pi.mul_apply,smul_eq_mul,add_mul,mul_assoc]

theorem test_positive_zero (hR : 0 < R) (hf : ContinuousOn f (disk n R))
    (ht : ∀ g, Cap R g → Positive R g → integralPair R g f = 0) : EqOn f 0 (disk n R) := by
  refine robin_test_zero hR hf fun g hg hb => ?_
  have hu := model_cap n R
  have hp := model_positive n hR
  obtain ⟨t,hp',hc,hd⟩ := hu.perturb hp hg hb
  have he := ht _ hc hd
  rw [integral_pair_left hu.reg.cont hg.cont hf,ht _ hu hp,zero_add] at he
  exact (mul_eq_zero.mp he).resolve_left hp'.ne'

theorem density_proportional (hR : 0 < R) (hf : ContinuousOn f (disk n R))
    (hg : ContinuousOn g (disk n R))
    (ht : ∀ v, Cap R v → Positive R v → integralPair R v g = c * integralPair R v f) :
    EqOn g (c • f) (disk n R) := by
  have hh : EqOn (g-c • f) 0 (disk n R) := by
    refine test_positive_zero hR (hg.sub (continuousOn_const.smul hf)) fun v hv hp => ?_
    have he := ht v hv hp
    suffices h : integralPair R v (g-c • f) = integralPair R v g - c * integralPair R v f by
      rw [h,he,sub_self]
    unfold integralPair
    erw [← integral_const_mul,← integral_sub ((hv.reg.cont.mul hg).integrableOn_compact
        (disk_compact _ _)) (((hv.reg.cont.mul hf).integrableOn_compact (disk_compact _ _)).const_mul c)]
    refine setIntegral_congr_fun (disk_compact n R).measurableSet fun x _ => ?_
    simp only [Pi.sub_apply,Pi.smul_apply,Pi.mul_apply,smul_eq_mul,mul_sub,mul_left_comm]
  exact fun _ hx => sub_eq_zero.mp (hh hx)

end CapillaryLp

