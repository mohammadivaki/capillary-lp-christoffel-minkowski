import CapillaryLp.WeightedIntegral
import Mathlib.Analysis.Calculus.BumpFunction.Normed

/-! # Averages on balls which shrink to the rim -/
noncomputable section

open Set Metric Filter Topology TauCeti
open scoped NNReal RealInnerProductSpace ContDiff

namespace CapillaryLp.DiskSpace

variable {ι : Type} {n : ℕ} {R : ℝ} {α : ℝ≥0} {x y : E n}
    {X Y Z : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {f f' : E n → X} {g : E n → Y} {D : E n → E n →L[ℝ] X} {m j : ℕ}
    {u v : E n → ℝ} {a b : E n}

open MeasureTheory

variable {s : Set (E n)} {F : E n × E n → X} {G : E n × E n → E n}

variable {η : E n → ℝ} {K : E n × E n → ℝ}


structure Cutoff (R : ℝ) (η : E n → ℝ) : Prop where
  smooth : ContDiff ℝ ∞ η
  support : tsupport η ⊆ disk n R
  mass : (∫ y in disk n R, η y) = 1

theorem cutoff_exists (n : ℕ) (hR : 0 < R) : ∃ η : E n → ℝ, Cutoff R η := by
  let ψ : ContDiffBump (0:E n) := ⟨R/2,R,by positivity,by linarith⟩
  have ht : tsupport (ψ.normed volume) ⊆ disk n R := by rw [ψ.tsupport_normed_eq]
  refine ⟨ψ.normed volume,ψ.contDiff_normed,ht,?_⟩
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero
    (fun y hy => image_eq_zero_of_notMem_tsupport (mt (@ht y) hy)),ψ.integral_normed]

def depth (R : ℝ) (x : E n) := (q R x - 1)/2
def sample (R : ℝ) (p : E n × E n) := p.1 + depth R p.1 • p.2

theorem depth_cd (n : ℕ) (R : ℝ) : ContDiff ℝ ∞ (depth (n:=n) R) :=
  ((q_cd R n).sub contDiff_const).div_const 2

theorem sample_cd (n : ℕ) (R : ℝ) : ContDiff ℝ ∞ (sample (n:=n) R) :=
  contDiff_fst.add (((depth_cd n R).comp contDiff_fst).smul contDiff_snd)

theorem depth_zero (hR : 0 < R) (hx : ‖x‖ = R) : depth R x = 0 := by
  simp [depth,q_one hR hx]

theorem depth_radial (hR : 0 < R) (hx : ‖x‖ = R) : fderiv ℝ (depth R) x x = 1 := by
  rw [show depth (n:=n) R = (2:ℝ)⁻¹ • (fun z => q R z - 1) by
    funext; simp [depth,div_eq_inv_mul]]
  rw [(((q_deriv R x).sub_const 1).const_smul (2:ℝ)⁻¹).fderiv]
  change (2:ℝ)⁻¹ * (2/R^2 * ⟪x,x⟫) = 1
  rw [real_inner_self_eq_norm_sq,hx]
  field_simp

theorem sample_maps (n : ℕ) (hR : 0 < R) :
    MapsTo (sample R) (disk n R ×ˢ disk n R) (disk n R) := by
  rintro ⟨x,y⟩ ⟨hx,hy⟩
  have hx' := mem_disk.mp hx
  have hq : q R x ≤ 1 :=
    (div_le_one (by positivity : 0 < R^2)).mpr (pow_le_pow_left₀ (norm_nonneg _) hx' _)
  rw [mem_disk]
  apply (norm_add_le x (depth R x • y)).trans
  rw [norm_smul]
  apply (add_le_add_right (mul_le_mul_of_nonneg_left (mem_disk.mp hy) (norm_nonneg _)) _).trans
  rw [Real.norm_eq_abs,abs_of_nonpos (show depth R x ≤ 0 from
    div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hq) (by norm_num)),depth,q]
  field_simp
  nlinarith [sq_nonneg (R-‖x‖)]

def averageOp (R : ℝ) (K : E n × E n → ℝ) (u : E n → ℝ) :=
  intField (disk n R) (fun p => K p * u (sample R p))

theorem average_regular (hr : RangeCondition R α) (hK : ContDiff ℝ ∞ K)
    (hu : Regular R α m u) (hc : ContDiff ℝ m u) : Regular R α m (averageOp R K u) := by
  have hk : ContDiff ℝ ∞ (fun p => (ContinuousLinearMap.mul ℝ ℝ) (K p)) :=
    (ContinuousLinearMap.mul ℝ ℝ).contDiff.comp hK
  exact integrand_regular hr (disk_compact n R) hk (sample_cd n R) (sample_maps n hr.pos) hu hc


end CapillaryLp.DiskSpace

