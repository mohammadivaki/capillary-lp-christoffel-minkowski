import CapillaryLp.LLNSphereLimit
import CapillaryLp.TangentHolder

/-! # The third derivative from interior difference quotients -/

noncomputable section

open Set Metric Filter Topology
open scoped NNReal RealInnerProductSpace ContDiff Matrix.Norms.Elementwise

namespace CapillaryLp.DiskSpace.LLN

variable {n : ℕ} {R N : ℝ} {u v y h : E n → ℝ} {x a : E n}
    {A : E n → DualMat n} {β : E n → E n}

variable {α : ℝ≥0} {f : E n → ℝ} {M : ℝ≥0} {r : ℝ} {s : ℕ → ℝ}

def diffQuot (a : E n) (f : E n → ℝ) (t : ℝ) : E n → ℝ :=
  t⁻¹ • (shift (t • a) f - f)

theorem shift_bound (hR : 0 < R) (a : E n) :
    ∃ r : ℝ, 0 < r ∧ ∀ t ∈ Icc 0 r, ∀ z ∈ disk n (2*(R/4)), z+t • a ∈ disk n R := by
  let r := R/2 / (‖a‖+1)
  have hc : 0 < ‖a‖ + 1 := by positivity
  refine ⟨r,div_pos (half_pos hR) hc,fun t ht z hz => mem_disk.mpr ?_⟩
  apply (norm_add_le _ _).trans
  rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg ht.1]
  have hb := (le_div_iff₀ hc).mp ht.2
  linarith [ht.1,mem_disk.mp hz]

theorem diffQuot_uniform (hr : RangeCondition R α)
    (hm : ∀ t ∈ Icc 0 r, ∀ z ∈ disk n (2*(R/4)), z+t • a ∈ disk n R)
    (hs : ∀ j, s j ∈ Ioc 0 r) (hf : Regular R α 1 f) :
    Uniform α (fun j => diffQuot a f (s j)) (disk n (2*(R/4))) := by
  obtain ⟨g,hg,he,hg'⟩ := hf.extension hr.pos hr.low
  have hd (x) (_ : x ∈ disk n R) := hg.differentiable (by simp) x
  have hh := ((hg'.diff hr.pos hd).eval a).holds.uniform (ι:=ℕ × Icc 0 r)
    hr.low (disk_compact _ _)
  let P (j : ℕ) (t : ℝ) := shift (t • a) g
  let Q (j : ℕ) (t : ℝ) := shift (t • a) (directional a g)
  have hu : Uniform α (fun p : ℕ × Icc 0 r => Q p.1 p.2) (disk n (2*(R/4))) := by
    obtain ⟨K,L,h⟩ := hh
    refine ⟨K,L,fun p => ⟨HolderOnWith.of_dist_le (fun z hz y hy => ?_),fun _ hz =>
      (h p).2 _ (hm _ p.2.2 _ hz)⟩⟩
    simpa only [dist_add_right] using! (h p).1.dist_le (hm _ p.2.2 z hz) (hm _ p.2.2 y hy)
  have hq : Uniform α (quotient s P) (disk n (2*(R/4))) :=
    uniform_quotient (Q:=Q) hs (fun _ x hx t ht =>
      (hd _ (hm t ht x hx)).hasFDerivAt.comp_hasDerivAt t (line_deriv x a t)) hu
  refine hq.congr fun j z hz => ?_
  have hz' : z ∈ disk n R := by
    simpa using hm 0 ⟨le_rfl,(hs j).1.le.trans (hs j).2⟩ z hz
  simp only [quotient,P,shift,diffQuot,Pi.smul_apply,Pi.sub_apply,zero_smul,add_zero,
    he (hm _ (Ioc_subset_Icc_self (hs j)) z hz),he hz']

theorem diffQuot_lap (hu : ContDiffAt ℝ 2 u x) {t : ℝ}
    (hv : ContDiffAt ℝ 2 u (x+t • a)) :
    lap (diffQuot a u t) x = diffQuot a (lap u) t x := by
  have hi : D2 (shift (t • a) u - u) x = D2 u (x+t • a) - D2 u x := by
    rw [sub_eq_add_neg,← neg_one_smul ℝ u,D2_linear_comb (shift_cd hv) hu,shift_D2 hv,
      neg_one_smul,sub_eq_add_neg]
  simp [diffQuot,lap,D2_smul (show ContDiffAt ℝ 2 (shift (t • a) u - u) x from
    (shift_cd hv).sub hu),hi,Finset.sum_sub_distrib,← Finset.mul_sum,shift]

theorem directional_reg (hn : 0 < n) (hr : RangeCondition R α)
    (hu : C2 R u) (hf : Regular R α 1 (lap u)) (a : E n) :
    Regular (R/4/2) α 2 (directional a u) := by
  obtain ⟨r,hp,hm⟩ := shift_bound hr.pos a
  obtain ⟨t,ht,hl⟩ := secant_sequence hp
  have hi := hr.pos
  have he : disk n (2*(R/4)) ⊆ disk n R :=
    closedBall_subset_closedBall (by linarith)
  have hv : Regular R α 1 u :=
    ⟨holds_c1 hr.high.le (disk_compact _ _) (fun _ hx => (hu _ hx).of_le (by norm_num)),_,
      holds_c1 hr.high.le (disk_compact _ _) (fun _ hx => (hu _ hx).fderiv_right (by norm_num)),
      fun _ hx => (hu.diff hx).hasFDerivAt.hasFDerivWithinAt⟩
  obtain ⟨_,M,hM⟩ := diffQuot_uniform hr hm ht hv
  have hc (j : ℕ) : C2 (2*(R/4)) (diffQuot a u (t j)) := fun z hz =>
    contDiffAt_const.smul ((shift_cd (hu _ (hm _ (Ioc_subset_Icc_self (ht j)) z hz))).sub
      (hu _ (he hz)))
  have hb (j : ℕ) (z : E n) (hz : z ∈ disk n (2*(R/4))) :
      |diffQuot a u (t j) z| ≤ M := by rw [← Real.norm_eq_abs]; exact (hM j).2 z hz
  apply sphere_closed_reg hn ⟨by positivity,hr.low,hr.high⟩ hc hb
  · exact (diffQuot_uniform hr hm ht hf).congr fun j z hz =>
      (diffQuot_lap (hu _ (he hz)) (hu _ (hm _ (Ioc_subset_Icc_self (ht j)) z hz))).symm
  · intro z hz
    have hu' := hu.diff (closedBall_subset_closedBall (by linarith : R/4/2 ≤ R) hz)
    have hd := fderiv_line hu' a
    have hg := (hd.tendsto_slope.mono_left (nhdsGT_le_nhdsNE 0)).comp hl
    simpa only [slope_def_field,Function.comp_def,sub_zero,add_zero,zero_smul,
      diffQuot,shift,Pi.smul_apply,Pi.sub_apply,smul_eq_mul,div_eq_inv_mul,directional] using hg

theorem lap_regular_three (hn : 0 < n) (hr : RangeCondition R α)
    (hu : C2 R u) (hf : Regular R α 1 (lap u)) :
    Regular (R/4/2) α 3 u := by
  have he : disk n (R/4/2) ⊆ disk n R :=
    closedBall_subset_closedBall (by linarith [hr.pos])
  exact ⟨holds_c1 hr.high.le (disk_compact _ _)
    (fun _ hx => (hu _ (he hx)).of_le (by norm_num)),fderiv ℝ u,
    Regular.clm hr.high.le (fun a => directional_reg hn hr hu hf a),
    fun _ hx => (hu.diff (he hx)).hasFDerivAt.hasFDerivWithinAt⟩

end CapillaryLp.DiskSpace.LLN
