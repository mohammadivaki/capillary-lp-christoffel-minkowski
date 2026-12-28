import CapillaryLp.RobinPolynomial

/-! # Polynomial convolution kernels on a ball -/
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

def kernel (T : ℝ) (j : ℕ) (x : E n) := (T^2 - ‖x‖^2)^j

def moment (T : ℝ) (j : ℕ) (f : E n → ℝ) (x : E n) :=
  ∫ y in disk n T, kernel T j (x-y) * f y

theorem kernel_cont (n j : ℕ) (T : ℝ) : Continuous (kernel (n := n) T j) := by
  unfold kernel
  fun_prop

theorem moment_integrable (hf : ContinuousOn f (disk n T)) (x : E n) (j : ℕ) :
    IntegrableOn (fun y => kernel T j (x-y) * f y) (disk n T) volume :=
  (((kernel_cont n j T).comp (continuous_const.sub continuous_id)).continuousOn.mul hf).integrableOn_compact
    (disk_compact n T)

def coord (i : Fin n) (x : E n) := x i

theorem coord_hom (i : Fin n) : coord i ∈ hom n 1 := by
  refine ⟨(EuclideanSpace.proj i : E n →L[ℝ] ℝ).contDiff,fun t x => ?_⟩
  simp [coord]

def crossMoment (T : ℝ) (j : ℕ) (f : E n → ℝ) (x : E n) :=
  ∫ y in disk n T, kernel T j (x-y) * (⟪x,y⟫ * f y)

theorem crossMoment_eq (hf : ContinuousOn f (disk n T)) (j : ℕ) :
    crossMoment T j f = ∑ i : Fin n, coord i * moment T j (coord i * f) := by
  funext x
  have hh (i : Fin n) : ContinuousOn (coord i * f) (disk n T) :=
    (hom_smooth (coord_hom i)).continuous.continuousOn.mul hf
  let F (i : Fin n) (y : E n) := coord i x * (kernel T j (x-y) * (coord i * f) y)
  have hi (i : Fin n) : IntegrableOn (F i) (disk n T) volume :=
    (moment_integrable (hh i) x j).const_mul _
  rw [Finset.sum_apply]
  simp only [Pi.mul_apply,moment,← integral_const_mul]
  change _ = ∑ i : Fin n, ∫ y in disk n T, F i y
  rw [← integral_finsetSum _ (fun i _ => hi i)]
  refine setIntegral_congr_fun (disk_compact n T).measurableSet fun y _ => ?_
  rw [EuclideanSpace.inner_eq_star_dotProduct,star_trivial,dotProduct,
    Finset.sum_mul,Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by simp [F,coord]; ring

theorem moment_succ (hf : ContinuousOn f (disk n T)) (j : ℕ) :
    moment T (j+1) f =
      (fun x => T^2 - ‖x‖^2) * moment T j f -
        moment T j (fun y => ‖y‖^2 * f y) + (2:ℝ) • crossMoment T j f := by
  funext x
  have hg : ContinuousOn (fun y => ‖y‖^2 * f y) (disk n T) :=
    (continuousOn_id.norm.pow 2).mul hf
  have hh : ContinuousOn (fun y => ⟪x,y⟫ * f y) (disk n T) :=
    (continuousOn_const.inner (𝕜 := ℝ) continuousOn_id).mul hf
  have hi := (moment_integrable hf x j).const_mul (T^2 - ‖x‖^2)
  have hl := moment_integrable hg x j
  have hk := (moment_integrable hh x j).const_mul 2
  simp only [Pi.add_apply,Pi.sub_apply,Pi.smul_apply,Pi.mul_apply,smul_eq_mul,
    moment,crossMoment,← integral_const_mul]
  rw [← integral_sub hi hl,← integral_add (hi.sub' hl) hk]
  refine setIntegral_congr_fun (disk_compact n T).measurableSet fun y _ => ?_
  simp only [kernel,norm_sub_sq_real]
  ring

theorem radial_poly (n : ℕ) (T : ℝ) :
    (fun x : E n => T^2 - ‖x‖^2) ∈ poly n 2 := by
  rw [show (fun x : E n => T^2 - ‖x‖^2) = (fun _ => T^2) - (2:ℝ) • quad by
    funext x; simp [quad]]
  exact Submodule.sub_mem _ (poly_const _ _) (Submodule.smul_mem _ _ (hom_poly (quad_hom n) le_rfl))

theorem moment_poly (hf : ContinuousOn f (disk n T)) (j : ℕ) :
    moment T j f ∈ poly n (2*j) := by
  induction j generalizing f with
  | zero =>
    unfold moment
    simp only [kernel,pow_zero,one_mul]
    exact poly_const _ _
  | succ j ih =>
    rw [moment_succ hf,crossMoment_eq hf]
    refine Submodule.add_mem _ (Submodule.sub_mem _ ?_ ?_) (Submodule.smul_mem _ _ ?_)
    · exact poly_mono (by omega : 2+2*j ≤ 2*(j+1)) (poly_mul (radial_poly n T) (ih hf))
    · exact poly_mono (by omega : 2*j ≤ 2*(j+1)) (ih ((continuousOn_id.norm.pow 2).mul hf))
    · refine Submodule.sum_mem _ (fun i _ => ?_)
      exact poly_mono (by omega : 1+2*j ≤ 2*(j+1))
        (poly_mul (hom_poly (coord_hom i) le_rfl)
          (ih ((hom_smooth (coord_hom i)).continuous.continuousOn.mul hf)))

end PolynomialData


end CapillaryLp

