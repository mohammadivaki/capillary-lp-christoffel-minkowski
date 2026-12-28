import CapillaryLp.LLNRobinLimit

/-! # A priori bounds for S with zero boundary data -/
noncomputable section
open Set Metric Filter Topology TauCeti
open scoped NNReal RealInnerProductSpace ContDiff Matrix.Norms.Elementwise

namespace CapillaryLp.DiskSpace.LLN.RobinProblem

variable {n : ℕ} {R : ℝ} {α : ℝ≥0} {u f : E n → ℝ} {x : E n}
    {U : ℕ → E n → ℝ} {B : ℝ≥0}

theorem derivatives_zero (hR : 0 < R) (hu : C2 R u) (he : EqOn u 0 (disk n R))
    (hx : x ∈ disk n R) : derivatives u x = 0 := by
  have hd : EqOn (fderiv ℝ u) 0 (disk n R) := fun y hy =>
    (disk_deriv_eq (g:=fun _ => 0) hR hy (hu.diff hy) (differentiableAt_const _) he).trans
      (by simp)
  have hh : D2 u x = 0 :=
    (disk_deriv_eq (g:=fun _ => 0) hR hx (hu.diffD hx) (differentiableAt_const _) hd).trans
      (by simp)
  exact Prod.ext (he hx) (Prod.ext (hd hx) hh)

theorem derivatives_smul (c : ℝ) (hu : ContDiffAt ℝ 2 u x) :
    derivatives (c • u) x = c • derivatives u x := by
  rw [derivatives,derivatives,D2_smul hu,fderiv_const_smul (cd2_diff hu)]
  rfl

theorem S₁_smul (c : ℝ) (hu : ContDiffAt ℝ 2 u x) : S₁ (c • u) x = c * S₁ u x := by
  simp [S₁,lap,D2_smul hu,Finset.mul_sum]

theorem S₂_smul (R c : ℝ) (hu : ContDiffAt ℝ 2 u x) :
    S₂ R (c • u) x = c * S₂ R u x := by
  simp [S₂,fderiv_const_smul (cd2_diff hu),mul_add]

theorem jet_bound_of_norm (h : ∀ x ∈ disk n R, ‖derivatives u x‖ ≤ B) :
    JetBound R B u := by
  simp only [derivatives,Prod.norm_def,max_le_iff] at h
  exact ⟨fun _ hx => (h _ hx).1,fun _ hx => (h _ hx).2.1,fun _ hx => (h _ hx).2.2⟩

theorem no_unit_sequence (hn : 0 < n) (hr : RangeCondition R α)
    (hc : ∀ i, C2 R (U i)) (hb : ∀ i x, ‖x‖ = R → S₂ R (U i) x = 0)
    (hU : UniformRegular R α 2 U)
    (hf : ∀ x ∈ disk n R, Tendsto (fun i => S₁ (U i) x) atTop (𝓝 0))
    (h₁ : ∀ i, ∃ x ∈ disk n R, ‖derivatives (U i) x‖ = 1) : False := by
  obtain ⟨u,_,hu,hi,he,w,_,hw⟩ := limit_S (f:=0) hr hc hb hU hf
  have hz : EqOn u 0 (disk n R) := fun _ hx =>
    S_kernel hn hr.pos hu (fun _ hy => hi hy) he hx
  obtain ⟨i,hi⟩ := (Metric.tendstoUniformlyOn_iff.mp hw 1 one_pos).exists
  obtain ⟨x,hx,hx'⟩ := h₁ (w i)
  have hh := hi x hx
  rw [derivatives_zero hr.pos hu hz hx,dist_zero_left,hx'] at hh
  exact lt_irrefl _ hh

theorem large_values (hc : ∀ i, C2 R (U i))
    (h : ¬ ∃ B : ℝ≥0, ∀ i, JetBound R B (U i)) (j : ℕ) :
    ∃ i x, x ∈ disk n R ∧ (j:ℝ) + 1 < ‖derivatives (U i) x‖ ∧
      ∀ y ∈ disk n R, ‖derivatives (U i) y‖ ≤ ‖derivatives (U i) x‖ := by
  have hh : ¬ ∀ i, ∀ x ∈ disk n R, ‖derivatives (U i) x‖ ≤ (j:ℝ) + 1 := by
    intro ht
    refine h ⟨j+1,fun i => jet_bound_of_norm ?_⟩
    simpa using ht i
  push Not at hh
  obtain ⟨i,x,hx,hx'⟩ := hh
  obtain ⟨z,hz,hm⟩ := (disk_compact _ _).exists_isMaxOn ⟨x,hx⟩ (derivatives_cont (hc i)).norm
  exact ⟨i,z,hz,hx'.trans_le (hm hx),fun _ hy => hm hy⟩

theorem bounded_derivatives (hn : 0 < n) (hr : RangeCondition R α)
    (hc : ∀ i, C2 R (U i)) (hb : ∀ i x, ‖x‖ = R → S₂ R (U i) x = 0)
    (hl : Uniform α (fun i => S₁ (U i)) (disk n R)) :
    ∃ B : ℝ≥0, ∀ i, JetBound R B (U i) := by
  by_contra h
  choose i z hz hm hmax using large_values hc h
  let m j := ‖derivatives (U (i j)) (z j)‖
  have h₁ (j : ℕ) : 1 < m j := (le_add_of_nonneg_left (Nat.cast_nonneg j)).trans_lt (hm j)
  have hp (j : ℕ) : 0 < m j := one_pos.trans (h₁ j)
  let V j := (m j)⁻¹ • U (i j)
  have hv : ∀ j, C2 R (V j) := fun j x hx => contDiffAt_const.smul (hc _ _ hx)
  have hvb (j : ℕ) (x : E n) (hx : ‖x‖ = R) : S₂ R (V j) x = 0 := by
    unfold V
    rw [S₂_smul R _ (hc _ x (mem_disk.mpr hx.le)),hb _ x hx,mul_zero]
  have hnorm (j : ℕ) (x : E n) (hx : x ∈ disk n R) :
      ‖derivatives (V j) x‖ = (m j)⁻¹ * ‖derivatives (U (i j)) x‖ := by
    unfold V
    rw [ derivatives_smul _ (hc _ _ hx),norm_smul,
      Real.norm_of_nonneg (inv_nonneg.mpr (hp j).le)]
  have hB (j : ℕ) : JetBound R 1 (V j) := by
    refine jet_bound_of_norm fun x hx => ?_
    rw [hnorm j x hx,NNReal.coe_one,inv_mul_le_iff₀ (hp j),mul_one]
    exact hmax j x hx
  have hi : Uniform α (fun j (_ : E n) => (m j)⁻¹) (disk n R) := by
    refine ⟨0,1,fun j => ⟨HolderOnWith.of_dist_le (by simp),fun _ _ => ?_⟩⟩
    rw [Real.norm_of_nonneg (inv_nonneg.mpr (hp j).le),NNReal.coe_one]
    exact inv_le_one_of_one_le₀ (h₁ j).le
  have hvl : Uniform α (fun j => S₁ (V j)) (disk n R) :=
    (hi.mul (hl.subsequence i)).congr fun j x hx => (S₁_smul _ (hc _ _ hx)).symm
  have hV := uniform_two hn hr hv hvb hB hvl
  have ht : Tendsto m atTop atTop :=
    tendsto_atTop_mono (fun j => (le_add_of_nonneg_right one_pos.le).trans (hm j).le)
      tendsto_natCast_atTop_atTop
  obtain ⟨_,K,hK⟩ := hl
  refine no_unit_sequence hn hr hv hvb hV ?_ ?_
  · intro x hx
    have hh := ht.inv_tendsto_atTop.const_mul (K:ℝ)
    rw [mul_zero] at hh
    refine squeeze_zero_norm (fun j => ?_) hh
    change ‖S₁ ((m j)⁻¹ • U (i j)) x‖ ≤ _
    rw [S₁_smul _ (hc _ _ hx),norm_mul,Real.norm_of_nonneg (inv_nonneg.mpr (hp j).le),mul_comm]
    exact mul_le_mul_of_nonneg_right ((hK (i j)).2 x hx) (inv_nonneg.mpr (hp j).le)
  · intro j
    exact ⟨z j,hz j,(hnorm j _ (hz j)).trans (inv_mul_cancel₀ (hp j).ne')⟩

end CapillaryLp.DiskSpace.LLN.RobinProblem
