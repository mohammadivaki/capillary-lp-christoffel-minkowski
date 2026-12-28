import CapillaryLp.Uniqueness

/-! # The mixed-volume inequality and the linearized equation -/
noncomputable section

open Set Metric Filter Topology
open scoped RealInnerProductSpace ContDiff

namespace CapillaryLp

variable {n : ℕ} {R : ℝ} {u v : E n → ℝ} {x y : E n}

open MeasureTheory

variable {m l : E n → ℝ} {a : ℝ}

def integralPair (R : ℝ) (u m : E n → ℝ) := ∫ x in disk n R, u x * m x

theorem integral_pair_positive (hR : 0 < R) (hu : ContinuousOn u (disk n R))
    (hm : ContinuousOn m (disk n R)) (hp : Positive R u) (hq : Positive R m) :
    0 < integralPair R u m := by
  have he (x : E n) (hx : x ∈ disk n R) := mul_pos (hp x hx) (hq x hx)
  exact disk_integral_pos hR (hu.mul hm) (fun _ hx => (he _ hx).le) (zero_mem_disk n hR.le)
    (he _ (zero_mem_disk n hR.le))

theorem integral_pair_add (hu : ContinuousOn u (disk n R)) (hv : ContinuousOn v (disk n R))
    (hm : ContinuousOn m (disk n R)) (hl : ContinuousOn l (disk n R)) :
    (∫ x in disk n R, u x * m x + v x * l x) = integralPair R u m + integralPair R v l :=
  integral_add ((hu.mul hm).integrableOn_compact (disk_compact _ _))
    ((hv.mul hl).integrableOn_compact (disk_compact _ _))

theorem integral_pair_equal (hu : ContinuousOn u (disk n R)) (hv : ContinuousOn v (disk n R))
    (hm : ContinuousOn m (disk n R)) (ha : a < 1)
    (hs : integralPair R u l = integralPair R v m)
    (he : ∀ x ∈ disk n R, u x * (l x - m x) = a * (v x - u x) * m x) :
    integralPair R v m = integralPair R u m := by
  have h : integralPair R u l = (1-a) * integralPair R u m + a * integralPair R v m := by
    have hc : ContinuousOn (fun x => u x * m x) (disk n R) := hu.mul hm
    have hd : ContinuousOn (fun x => v x * m x) (disk n R) := hv.mul hm
    unfold integralPair
    rw [← integral_const_mul,← integral_const_mul,← integral_add
      ((hc.integrableOn_compact (disk_compact _ _)).const_mul (1-a))
      ((hd.integrableOn_compact (disk_compact _ _)).const_mul a)]
    refine setIntegral_congr_fun (disk_compact n R).measurableSet fun x hx => ?_
    linarith only [he x hx]
  apply mul_left_cancel₀ (sub_pos.mpr ha).ne'
  rw [hs] at h
  linarith only [h]

theorem integral_pair_rigidity (hR : 0 < R) (hu : ContinuousOn u (disk n R))
    (hv : ContinuousOn v (disk n R)) (hm : ContinuousOn m (disk n R))
    (hl : ContinuousOn l (disk n R)) (hp : Positive R u) (hq : Positive R m)
    (ha : 0 < a) (ha' : a < 1)
    (hs : integralPair R u l = integralPair R v m)
    (hf : integralPair R u m * integralPair R v l ≤ integralPair R u l ^ 2)
    (he : ∀ x ∈ disk n R, u x * (l x - m x) = a * (v x - u x) * m x) :
    EqOn v u (disk n R) := by
  have hd := integral_pair_equal hu hv hm ha' hs he
  rw [hs,hd,sq] at hf
  have ht := le_of_mul_le_mul_left hf (integral_pair_positive hR hu hm hp hq)
  have hc (x) (hx : x ∈ disk n R) :
      u x * (u x * m x + v x * l x - (u x * l x + v x * m x)) =
        a * m x * (v x - u x)^2 := by
    linarith only [congrArg (fun z => z * (v x - u x)) (he x hx)]
  have heq : EqOn (fun x => u x * l x + v x * m x)
      (fun x => u x * m x + v x * l x) (disk n R) := by
    refine eqOn_of_integral_le hR ?_ ?_ ?_ ?_
    · exact (hu.mul hl).add (hv.mul hm)
    · exact (hu.mul hm).add (hv.mul hl)
    · intro x hx
      apply sub_nonneg.mp
      apply nonneg_of_mul_nonneg_right _ (hp _ hx)
      rw [hc _ hx]
      exact mul_nonneg (mul_pos ha (hq _ hx)).le (sq_nonneg _)
    · rw [integral_pair_add hu hv hm hl,integral_pair_add hu hv hl hm,hs,hd]
      exact add_le_add_right ht _
  intro x hx
  have h := hc x hx
  have hh : u x * l x + v x * m x = u x * m x + v x * l x := heq hx
  rw [hh,sub_self,mul_zero] at h
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp
    ((mul_eq_zero.mp h.symm).resolve_left (mul_pos ha (hq x hx)).ne'))


end CapillaryLp

