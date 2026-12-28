import CapillaryLp.LLNKernelNorm
import CapillaryLp.LLNFormulaBounds

/-! # Interpolation with a parameter on the closed ball -/
noncomputable section

open Set Metric Filter Topology TauCeti
open scoped NNReal RealInnerProductSpace ContDiff Matrix.Norms.Elementwise

namespace CapillaryLp.DiskSpace.LLN

open HolderModel

variable {ι : Type} {n m : ℕ} {R : ℝ} {α : ℝ≥0}
    {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]

namespace Kernel

variable {F : ι → E n → X} {s a b c : ι → ℝ}
    {U Y G : ι → E n → ℝ} {A : ι → E n → DualMat n}

/-- A common bound for the functions after multiplication by the given weights. -/
def Bound (R : ℝ) (c : ι → ℝ) (F : ι → E n → X) : Prop :=
  ∃ B : ℝ, 0 < B ∧ ∀ i x, x ∈ disk n R → c i * ‖F i x‖ ≤ B

omit [NormedSpace ℝ X] in
theorem Bound.mono (h : Bound R a F) (hle : ∀ i, b i ≤ a i) : Bound R b F := by
  obtain ⟨B,hB,h⟩ := h
  exact ⟨B,hB,fun i x hx => (mul_le_mul_of_nonneg_right (hle i) (norm_nonneg _)).trans (h i x hx)⟩

omit [NormedSpace ℝ X] in
theorem bound_uniform (h : Uniform α F (disk n R)) : Bound R (fun _ => 1) F := by
  obtain ⟨_,B,h⟩ := h
  exact ⟨B+1,by positivity,fun i x hx => by rw [one_mul]; exact ((h i).2 _ hx).trans (by linarith)⟩

theorem bound_scale (h : Uniform α (fun i => c i • F i) (disk n R)) : Bound R c F := by
  obtain ⟨_,B,h⟩ := h
  refine ⟨B+1,by positivity,fun i x hx => ?_⟩
  have hh := (h i).2 x hx
  dsimp only at hh
  rw [Pi.smul_apply,norm_smul,Real.norm_eq_abs] at hh
  exact (mul_le_mul_of_nonneg_right (le_abs_self _) (norm_nonneg _)).trans (hh.trans (by linarith))

private theorem taylor_bound {f : E n → X} {x y : E n} {C : ℝ}
    (hc : ∀ x ∈ disk n R, ContDiffAt ℝ 2 f x) (hC : 0 ≤ C)
    (hb : ∀ x ∈ disk n R, ‖fderiv ℝ (fderiv ℝ f) x‖ ≤ C)
    (hx : x ∈ disk n R) (hy : y ∈ disk n R) :
    ‖f y - f x - fderiv ℝ f x (y - x)‖ ≤ C * ‖y - x‖ * ‖y - x‖ := by
  let V := disk n R ∩ closedBall x ‖y - x‖
  have hv : Convex ℝ V := (disk_convex n R).inter (convex_closedBall _ _)
  have he (z) (hz : z ∈ V) : ‖fderiv ℝ f z - fderiv ℝ f x‖ ≤ C * ‖y - x‖ := by
    refine ((disk_convex n R).norm_image_sub_le_of_norm_fderiv_le
      (fun p hp => ((hc p hp).fderiv_right (m:=1) (by norm_num)).differentiableAt one_ne_zero)
      hb hx hz.1).trans (mul_le_mul_of_nonneg_left ?_ hC)
    rw [← dist_eq_norm]
    exact mem_closedBall.mp hz.2
  exact hv.norm_image_sub_le_of_norm_fderiv_le' (fun z (hz : z ∈ V) =>
    (hc z hz.1).differentiableAt (by simp)) he ⟨hx,mem_closedBall_self (norm_nonneg _)⟩
    ⟨hy,mem_closedBall.mpr (dist_eq_norm y x).le⟩

private theorem gradient_bound {f : E n → X} {a b c B C : ℝ}
    (hR : 0 < R) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hle : c ≤ a) (hs : c^2 ≤ a*b)
    (hf : ∀ x ∈ disk n R, ContDiffAt ℝ 2 f x)
    (hB : 0 < B) (hC : 0 < C) (h₀ : ∀ x ∈ disk n R, a * ‖f x‖ ≤ B)
    (h₂ : ∀ x ∈ disk n R, b * ‖fderiv ℝ (fderiv ℝ f) x‖ ≤ C) (x : E n) (hx : x ∈ disk n R) :
    c * ‖fderiv ℝ f x‖ ≤ 2 * (2*B + C*(2*R)^2) / R := by
  let D := fderiv ℝ f x
  let r := c/a
  have hr : 0 < r := div_pos hc ha
  have hr' : r ≤ 1 := (div_le_one ha).mpr hle
  have ht (y : E n) (hy : y ∈ disk n R) : c * ‖D (y-x)‖ ≤ 2*B + C*(2*R)^2 := by
    let z := x + r • (y-x)
    have hz : z ∈ disk n R := (disk_convex _ _).add_smul_mem hx
      (by simpa only [add_sub_cancel] using hy) ⟨hr.le,hr'⟩
    have hu : ‖z-x‖ ≤ r * (2*R) := by
      rw [show z-x = r • (y-x) by unfold z; abel,norm_smul,Real.norm_of_nonneg hr.le]
      exact mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans
        (by rw [two_mul]; exact add_le_add (mem_disk.mp hy) (mem_disk.mp hx))) hr.le
    have he := taylor_bound hf (div_pos hC hb).le
      (fun p hp => (le_div_iff₀' hb).mpr (h₂ _ hp)) hx hz
    have hv : a * ‖f z - f x - D (z - x)‖ ≤ C * (2*R)^2 := by
      refine (mul_le_mul_of_nonneg_left (he.trans
        (show _ ≤ (C / b) * (r * (2*R)) * (r * (2*R)) by gcongr)) ha.le).trans ?_
      unfold r
      field_simp
      nlinarith
    have hd : c * ‖D (y-x)‖ = a * ‖D (z-x)‖ := by
      rw [show z-x = r • (y-x) by unfold z; abel,map_smul,norm_smul,Real.norm_of_nonneg hr.le]
      unfold r
      field_simp
    rw [hd]
    have hn := norm_sub_le (f z - f x) (f z - f x - D (z-x))
    rw [sub_sub_cancel] at hn
    linarith [mul_le_mul_of_nonneg_left hn ha.le,
      mul_le_mul_of_nonneg_left (norm_sub_le (f z) (f x)) ha.le, h₀ x hx,h₀ z hz]
  rw [mul_comm,← le_div_iff₀ hc]
  refine ContinuousLinearMap.opNorm_le_of_unit_norm (by positivity) ?_
  intro v hv
  have hy : R • v ∈ disk n R := mem_disk.mpr (by rw [norm_smul,hv,mul_one,Real.norm_of_nonneg hR.le])
  have hj := norm_sub_le (D (R • v-x)) (D (0-x))
  rw [← map_sub,sub_sub_sub_cancel_right,sub_zero,map_smul,norm_smul,Real.norm_of_nonneg hR.le] at hj
  rw [le_div_iff₀ hc,le_div_iff₀ hR]
  change ‖D v‖ * c * R ≤ _
  linarith [mul_le_mul_of_nonneg_left hj hc.le,ht _ hy,ht _ (zero_mem_disk n hR.le)]

theorem Bound.gradient (h : Bound R a F)
    (hd : Bound R b (fun i => fderiv ℝ (fderiv ℝ (F i))))
    (hR : 0 < R) (hf : ∀ i x, x ∈ disk n R → ContDiffAt ℝ 2 (F i) x)
    (hc : ∀ i, 0 < c i) (hle : ∀ i, c i ≤ a i) (hs : ∀ i, c i ^ 2 ≤ a i * b i) :
    Bound R c (fun i => fderiv ℝ (F i)) := by
  obtain ⟨B,hB,h⟩ := h
  obtain ⟨C,hC,hd⟩ := hd
  refine ⟨2 * (2*B + C*(2*R)^2) / R,by positivity,fun i => ?_⟩
  have ha := (hc i).trans_le (hle i)
  have hb : 0 < b i := pos_of_mul_pos_right ((sq_pos_of_pos (hc i)).trans_le (hs i)) ha.le
  exact gradient_bound hR ha hb (hc i) (hle i) (hs i) (hf i) hB hC (h i) (hd i)

theorem Bound.holder (h : Bound R a F) (hd : Bound R b (fun i => fderiv ℝ (F i)))
    (ha : α ≤ 1) (hs : ∀ i, 1 ≤ s i) (hb : ∀ i, 0 < b i)
    (hf : ∀ i x, x ∈ disk n R → DifferentiableAt ℝ (F i) x) (hc : ∀ i, 0 ≤ c i)
    (h₀ : ∀ i, c i * s i ^ (α:ℝ) ≤ a i) (h₁ : ∀ i, c i * s i ^ (α:ℝ) ≤ s i * b i) :
    Uniform α (fun i => c i • F i) (disk n R) := by
  obtain ⟨B,hB,h⟩ := h
  obtain ⟨C,hC,hd⟩ := hd
  refine ⟨(2*B+C).toNNReal,B.toNNReal,fun i => ?_⟩
  have hp := one_pos.trans_le (hs i)
  have hq := Real.one_le_rpow (hs i) α.coe_nonneg
  have hc' (x : E n) (hx : x ∈ disk n R) :
      c i * s i ^ (α:ℝ) * ‖F i x‖ ≤ B :=
    (mul_le_mul_of_nonneg_right (h₀ i) (norm_nonneg _)).trans (h i x hx)
  constructor
  · refine HolderOnWith.of_dist_le fun x hx y hy => ?_
    have ht : c i * s i ^ (α:ℝ) * ‖F i x - F i y‖ ≤
        (2*B+C) * (s i * dist x y) ^ (α:ℝ) := by
      have ht := mul_nonneg hp.le (dist_nonneg (x:=x) (y:=y))
      rcases le_total (s i * dist x y) 1 with hm | hm
      · have hv : s i * dist x y ≤ (s i * dist x y) ^ (α:ℝ) := by
          simpa using Real.rpow_le_rpow_of_exponent_ge' ht hm α.coe_nonneg (show (α:ℝ) ≤ 1 by simpa)
        have hh := (disk_convex n R).norm_image_sub_le_of_norm_fderiv_le (hf i)
          (fun z hz => (le_div_iff₀' (hb i)).mpr (hd i _ hz)) hy hx
        refine (mul_le_mul_of_nonneg_right (h₁ i) (norm_nonneg _)).trans ?_
        refine (mul_le_mul_of_nonneg_left hh (mul_nonneg hp.le (hb i).le)).trans ?_
        rw [← dist_eq_norm,show s i * b i * (C / b i * dist x y) = C * (s i * dist x y) by
          have := hb i
          field_simp]
        exact mul_le_mul (by linarith) hv ht (by positivity)
      · have hh := mul_le_mul_of_nonneg_left (norm_sub_le (F i x) (F i y))
          (mul_nonneg (hc i) (one_pos.trans_le hq).le)
        have hle := Real.one_le_rpow hm α.coe_nonneg
        nlinarith only [hh,hc' x hx,hc' y hy,hC,
          mul_le_mul_of_nonneg_left hle (show 0 ≤ 2*B+C by positivity)]
    rw [Real.mul_rpow hp.le dist_nonneg,mul_comm (c i),mul_assoc,
      mul_left_comm (2*B+C)] at ht
    dsimp only
    rw [Pi.smul_apply,Pi.smul_apply,dist_smul₀,Real.norm_of_nonneg (hc i),
      Real.coe_toNNReal _ (by positivity),dist_eq_norm (F i x)]
    exact le_of_mul_le_mul_left ht (one_pos.trans_le hq)
  · intro x hx
    dsimp only
    rw [Pi.smul_apply,norm_smul,Real.norm_of_nonneg (hc i),Real.coe_toNNReal _ hB.le]
    exact (mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (hc i) hq)
      (norm_nonneg _)).trans (hc' x hx)

end Kernel

end CapillaryLp.DiskSpace.LLN
