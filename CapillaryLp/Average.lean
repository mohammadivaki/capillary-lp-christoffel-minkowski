import CapillaryLp.Moments
import CapillaryLp.Young
import TauCeti.Topology.MetricSpace.Holder

/-! # Averages with polynomial kernels -/
noncomputable section

open Set Metric Filter Topology
open scoped RealInnerProductSpace ContDiff

namespace CapillaryLp

variable {n : ℕ} {R : ℝ} {u v : E n → ℝ} {x y : E n}

namespace PolynomialData

variable {m d j : ℕ} {a b : E n}

open MeasureTheory
open scoped NNReal

variable {g f : E n → ℝ} {S T : ℝ} {α K : ℝ≥0}

def normalizer (n : ℕ) (T : ℝ) (j : ℕ) := ∫ z in disk n T, kernel T j z

def average (T : ℝ) (j : ℕ) (f : E n → ℝ) (x : E n) :=
  (∫ z in disk n T, kernel T j z * f (x-z)) / normalizer n T j

theorem kernel_nonneg (hx : x ∈ disk n T) (j : ℕ) : 0 ≤ kernel T j x :=
  pow_nonneg (sub_nonneg.mpr (pow_le_pow_left₀ (norm_nonneg _) (mem_disk.mp hx) _)) _

theorem normalizer_pos (n : ℕ) (hT : 0 < T) (j : ℕ) : 0 < normalizer n T j := by
  apply disk_integral_pos hT (kernel_cont n j T).continuousOn
    (fun x hx => kernel_nonneg hx j) (zero_mem_disk n hT.le)
  simp only [kernel,norm_zero,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,sub_zero]
  positivity

theorem average_moment (hx : x ∈ disk n R)
    (hf : ∀ y, T-R ≤ ‖y‖ → f y = 0) (j : ℕ) :
    average T j f x = moment T j f x / normalizer n T j := by
  unfold average moment
  congr 1
  have he (y : E n) (hy : y ∉ disk n T) : T < ‖y‖ := lt_of_not_ge (mt mem_disk.mpr hy)
  have he' (y : E n) (hy : y ∉ disk n T) : T-R ≤ ‖x-y‖ := by
    have hh := norm_sub_norm_le y x
    rw [norm_sub_rev y x] at hh
    linarith only [he y hy,hh,mem_disk.mp hx]
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero (s := disk n T)
    (f := fun z => kernel T j z * f (x-z)) (fun z hz => by rw [hf _ (he' z hz),mul_zero]),
    setIntegral_eq_integral_of_forall_compl_eq_zero (s := disk n T)
    (f := fun y => kernel T j (x-y) * f y)
      (fun z hz => by rw [hf _ (by linarith [he z hz,norm_nonneg x,mem_disk.mp hx]),mul_zero]),
    ← integral_sub_left_eq_self (fun z => kernel T j z * f (x-z)) volume x]
  simp

theorem kernel_estimate {g : E n → ℝ} {a b : ℝ} (j : ℕ)
    (h : ∀ z ∈ disk n T, |g z| ≤ kernel T j z * a + b) :
    |∫ z in disk n T, g z| ≤ normalizer n T j * a + ballVol n T * b := by
  have hi : IntegrableOn (fun z => kernel T j z * a) (disk n T) volume :=
    ((kernel_cont n j T).continuousOn.mul continuousOn_const).integrableOn_compact (disk_compact _ _)
  have hb : IntegrableOn (fun _ => b) (disk n T) volume :=
    continuousOn_const.integrableOn_compact (disk_compact _ _)
  have hh : IntegrableOn (fun z => kernel T j z * a + b) (disk n T) volume := hi.add hb
  have he := norm_integral_le_of_norm_le (f := g) hh
    ((ae_restrict_iff' (disk_compact n T).measurableSet).mpr
      (Eventually.of_forall fun z hz => by simpa only [Real.norm_eq_abs] using h z hz))
  rw [Real.norm_eq_abs,integral_add hi hb,integral_mul_const,setIntegral_const,smul_eq_mul] at he
  exact he

theorem average_holder (hT : 0 < T) (hα : 0 < α) (hf : HolderWith K α f) (j : ℕ) :
    HolderWith K α (average T j f) := by
  apply holderOnWith_univ.mp
  apply HolderOnWith.of_dist_le
  intro x _ y _
  have hi (x : E n) : IntegrableOn (fun z => kernel T j z * f (x-z)) (disk n T) volume :=
    ((kernel_cont n j T).mul ((hf.continuous hα).comp
      (continuous_const.sub continuous_id))).continuousOn.integrableOn_compact (disk_compact n T)
  have hn := normalizer_pos n hT j
  rw [Real.dist_eq,average,average,← sub_div,← integral_sub (hi x) (hi y),abs_div,
    abs_of_pos hn,div_le_iff₀ hn,mul_comm _ (normalizer _ _ _),← add_zero (_ * _),
    ← mul_zero (ballVol n T)]
  apply kernel_estimate
  intro z hz
  have he := hf.dist_le (x-z) (y-z)
  rw [dist_sub_right,Real.dist_eq] at he
  rw [← mul_sub,abs_mul,abs_of_nonneg (kernel_nonneg hz _),add_zero]
  exact mul_le_mul_of_nonneg_left he (kernel_nonneg hz j)

end PolynomialData


end CapillaryLp

