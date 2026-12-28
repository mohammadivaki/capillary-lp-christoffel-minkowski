import CapillaryLp.LLNObliqueThird

/-! # Recovery of the radial derivative from the elliptic equation -/
noncomputable section
open Set Metric Filter Topology TauCeti
open scoped NNReal RealInnerProductSpace ContDiff Matrix.Norms.Elementwise

namespace CapillaryLp.DiskSpace.LLN.Oblique

variable {ι : Type} {n m : ℕ} {R l L : ℝ} {α : ℝ≥0} {x : E n}
    {A : ι → E n → DualMat n} {U : ι → E n → ℝ} {V : E n → E n}

theorem mixed (hr : RangeCondition R α) (hu : ∀ i, C2 R (U i))
    (hf : UniformRegular R α (m+1) U) (hs : Smooth R V)
    (ht : UniformRegular R α (m+1) (fieldD V U)) :
    UniformRegular R α m (fun i x => D2 (U i) x (V x)) := by
  have hd (x) (hx : x ∈ disk n R) := (hs x hx).differentiableAt (by simp)
  have he := ht.diff hr.pos (fun i x hx => ((hu i).diffD hx).clm_apply (hd x hx))
  have hg := uniform_D hr hu hf
  have hv := UniformRegular.of_smooth (ι:=ι) hr (smooth_d hs) m
  apply UniformRegular.clm hr
  intro b
  refine ((he.eval b).sub (hg.ap (hv.eval b))).congr ?_
  intro i x hx
  change fderiv ℝ (fun y => fderiv ℝ (U i) y (V y)) x b - fderiv ℝ (U i) x (fderiv ℝ V x b) = _
  rw [D_field (hu i _ hx) (hd _ hx),add_sub_cancel_left]
  exact (hu i).symm hx b (V x)

theorem residue_bound (hr : RangeCondition R α) (hu : ∀ i, C2 R (U i))
    (hf : UniformRegular R α (m+1) U)
    (ht : ∀ a, UniformRegular R α (m+1) (fieldD (dir R a) U)) :
    UniformRegular R α m (fun i x => residue R x (D2 (U i) x)) := by
  apply UniformRegular.clm hr
  intro a
  apply UniformRegular.clm hr
  intro b
  have h₁ := UniformRegular.of_smooth (n:=n) (ι:=ι) (f:=stretch R) hr
    (fun _ _ => (stretch_cd R n).contDiffAt) m
  have h₂ := UniformRegular.of_smooth (ι:=ι) (f:=fun x => trim R x * ⟪x,a⟫) hr
    (fun _ _ => (trim_cd R n).contDiffAt.mul (contDiffAt_id.inner ℝ contDiffAt_const)) m
  have hi := UniformRegular.of_smooth (n:=n) (ι:=ι) (f:=id) hr (fun _ _ => contDiffAt_id) m
  have h₃ := (mixed hr hu hf (dir_tangent R a).reg (ht a)).eval b
  have h₄ := (mixed hr hu hf (dir_tangent R b).reg (ht b)).ap hi
  refine ((h₁.mul h₃).add (h₂.mul h₄)).congr ?_
  intro i x hx
  simp only [id_eq]
  rw [residue_eq,(hu i).symm hx x (dir R b x)]

theorem reciprocal {c : ℝ} (hc : 0 < c) (hf : UniformRegular R α m U)
    (h : ∀ i x, x ∈ disk n R → c ≤ U i x) :
    UniformRegular R α m (fun i x => (U i x)⁻¹) := by
  let t (r : ℝ) := Real.smoothTransition (r/c)
  have ht : ContDiff ℝ ∞ t := Real.smoothTransition.contDiff.comp (contDiff_id.div_const c)
  have hp (r : ℝ) : 0 < t r * r + (1 - t r) * c := by
    rcases le_or_gt r 0 with hr|hr
    · simp [t,Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg hr hc.le),hc]
    exact add_pos_of_pos_of_nonneg (mul_pos (Real.smoothTransition.pos_of_pos (div_pos hr hc)) hr)
      (mul_nonneg (sub_nonneg.mpr (Real.smoothTransition.le_one _)) hc.le)
  refine (hf.post (P:=fun r => (t r * r + (1 - t r) * c)⁻¹)
    (((ht.mul contDiff_id).add ((contDiff_const.sub ht).mul contDiff_const)).inv
      (fun r => (hp r).ne'))).congr ?_
  intro i x hx
  simp [t,Real.smoothTransition.one_of_one_le ((one_le_div hc).mpr (h i x hx))]

theorem normal_inverse (hr : RangeCondition R α) (hl : 0 < l)
    (hell : ∀ i x, x ∈ disk n R → EllipticBounds l L (A i x))
    (hA : UniformRegular R α m A) :
    UniformRegular R α m (fun i x => (normalCoeff R x (A i x))⁻¹) := by
  have ht := UniformRegular.of_smooth (n:=n) (ι:=ι) (f:=fun x => trim R x ^ 2) hr
    (fun _ _ => ((trim_cd R n).pow 2).contDiffAt) m
  have hp := UniformRegular.of_smooth (n:=n) (ι:=ι) (f:=spoke) hr
    (fun _ _ => (spoke_cd n).contDiffAt) m
  have hg := UniformRegular.of_smooth (n:=n) (ι:=ι) (f:=radialGap R) hr
    (fun _ _ => (radialGap_cd R n).contDiffAt) m
  have hw : UniformRegular R α m (fun i x => normalCoeff R x (A i x)) :=
    (ht.mul (UniformRegular.ap (X:=Mat n) (Y:=ℝ) hA (hp.linear (matOf n)))).add hg
  let f (x : E n) := trim R x ^ 2 * (l * ‖x‖^2) + radialGap R x
  have hc : Continuous f := (((trim_cd R n).continuous.pow 2).mul
    (continuous_const.mul (continuous_id.norm.pow 2))).add (radialGap_cd R n).continuous
  have hpos (x : E n) (hx : x ∈ disk n R) : 0 < f x := by
    by_cases hn : x = 0
    · subst x
      simpa [f,radialGap] using pow_pos (stretch_pos hr.pos (0:E n)) 2
    have hu := trim_pos hr.pos hx
    have he := pow_le_pow_left₀ (mul_nonneg hu.le (real_inner_self_nonneg (x:=x))) (trim_le R x) 2
    exact add_pos_of_pos_of_nonneg
      (mul_pos (pow_pos hu 2) (mul_pos hl (sq_pos_of_pos (norm_pos_iff.mpr hn)))) (sub_nonneg.mpr he)
  obtain ⟨c,hc',hb⟩ := compact_positive (disk_compact n R) hc.continuousOn hpos
  refine reciprocal hc' hw fun i x hx => (hb x hx).trans ?_
  rw [normalCoeff,matOf_spoke]
  have h := (hell i x hx).1 x
  rw [principal_form] at h
  exact add_le_add_left (mul_le_mul_of_nonneg_left h (sq_nonneg _)) _

theorem recover (hr : RangeCondition R α) (hl : 0 < l)
    (hell : ∀ i x, x ∈ disk n R → EllipticBounds l L (A i x))
    (hA : UniformRegular R α m A) (hu : ∀ i, C2 R (U i))
    (hU : UniformRegular R α (m+1) U)
    (ht : ∀ a, UniformRegular R α (m+1) (fieldD (dir R a) U))
    (hf : UniformRegular R α m (principalTrace A U)) : UniformRegular R α (m+2) U := by
  have hh := residue_bound hr hu hU ht
  have hp := UniformRegular.ap (X:=Mat n) (Y:=ℝ) hA (hh.linear (matOf n))
  have hi := UniformRegular.of_smooth (n:=n) (ι:=ι) (f:=id) hr (fun _ _ => contDiffAt_id) m
  have hs := UniformRegular.fixed (ι:=ι) (stretch_reg hr n m) hr.low
  have hn := normal_inverse hr hl hell hA
  have h₀ : UniformRegular R α m (fun i x => D2 (U i) x x x) := by
    refine (hn.mul (((hs.mul hf).sub hp).add ((hh.ap hi).ap hi))).congr ?_
    intro i x hx
    have hpos := normalCoeff_pos hr.pos hx (L:=A i x) (fun b hb => by
      have h := (hell i x hx).1 b
      rw [principal_form] at h
      exact (mul_pos hl (sq_pos_of_pos (norm_pos_iff.mpr hb))).trans_le h)
    simp only [id_eq,principalTrace]
    exact (congrArg (fun r : ℝ => (normalCoeff R x (A i x))⁻¹ * r)
      (normalCoeff_mul R x (A i x) (D2 (U i) x)).symm).trans (inv_mul_cancel_left₀ hpos.ne' _)
  have h₁ := UniformRegular.of_smooth (n:=n) (ι:=ι) (f:=fun x => trim R x ^ 2) hr
    (fun _ _ => ((trim_cd R n).pow 2).contDiffAt) m
  have h₂ := UniformRegular.of_smooth (n:=n) (ι:=ι) (f:=spoke) hr
    (fun _ _ => (spoke_cd n).contDiffAt) m
  have he := hh.add ((h₁.mul h₀).smul h₂)
  have hinv := UniformRegular.fixed (ι:=ι)
    ((stretch_reg hr n m).inv hr.low (fun x _ => (pow_pos (stretch_pos hr.pos x) 2).ne')) hr.low
  have hD : UniformRegular R α m (fun i => D2 (U i)) := by
    refine (hinv.smul he).congr ?_
    intro i x _
    simp only
    rw [residue,sub_add_cancel,inv_smul_smul₀ (pow_pos (stretch_pos hr.pos x) 2).ne']
  exact ⟨hU.uniform,_,⟨(uniform_D hr hu hU).uniform,_,hD,
    fun i x hx => ((hu i).diffD hx).hasFDerivAt.hasFDerivWithinAt⟩,
    fun i x hx => ((hu i).diff hx).hasFDerivAt.hasFDerivWithinAt⟩

end CapillaryLp.DiskSpace.LLN.Oblique
