import CapillaryLp.LLNObliqueWeight
import CapillaryLp.LLNKernelOblique

/-! # Elimination of the lower order norm by compactness -/
noncomputable section
open Set Metric Filter Topology TauCeti
open scoped NNReal RealInnerProductSpace ContDiff Matrix.Norms.Elementwise

namespace CapillaryLp.DiskSpace.LLN.Oblique

open HolderModel

variable {ι : Type} {n m : ℕ} {R d l L : ℝ} {α : ℝ≥0}
    {A : ι → E n → DualMat n} {U G : ι → E n → ℝ}

theorem sup_bound (hn : 2 ≤ n) (hr : RangeCondition R α) (hd : 0 < d) (hl : 0 < l)
    (hell : ∀ i x, x ∈ disk n R → EllipticBounds l L (A i x))
    (hu : ∀ i, C2 R (U i)) (hf : Uniform α (principalTrace A U) (disk n R))
    (hg : Uniform α G (disk n R))
    (hb : ∀ i x, ‖x‖ = R → fderiv ℝ (U i) x (d • x) + U i x = G i x) :
    ∃ B : ℝ, ∀ i x, x ∈ disk n R → ‖U i x‖ ≤ B := by
  obtain ⟨_,M,hf⟩ := hf
  obtain ⟨_,B,hg⟩ := hg
  let C := (M+1:ℝ)/l
  have hc : 0 < C := by unfold C; positivity
  have hm : (M:ℝ) < C*l := by unfold C; rw [div_mul_cancel₀ _ hl.ne']; linarith
  refine ⟨B+d*C*R^2+C*(R^2/2),fun i x hx => ?_⟩
  have hh (s : ℝ) (hs : ‖s‖ = 1) :
      -((B:ℝ)+d*C*R^2+C*(R^2/2)) ≤ s * U i x := by
    refine Kernel.weighted_lower hn hr.pos hl (hell i) hd (hu i) hc ?_ ?_ hx
    · intro z hz
      refine lt_of_le_of_lt (le_abs_self _) (lt_of_le_of_lt ?_ hm)
      rw [← Real.norm_eq_abs,norm_mul,hs,one_mul]
      exact (hf i).2 z hz
    intro z hz
    rw [hb i z hz]
    refine (abs_le.mp ?_).1
    rw [← Real.norm_eq_abs,norm_mul,hs,one_mul]
    exact (hg i).2 z (mem_disk.mpr hz.le)
  rw [Real.norm_eq_abs,abs_le]
  exact ⟨by simpa using hh 1 (by simp),by linarith only [hh (-1) (by simp)]⟩

theorem lower_estimate (hr : RangeCondition R α) (hu : ∀ i, Regular R α m (U i))
    (hb : ∃ B : ℝ, ∀ i x, x ∈ disk n R → ‖U i x‖ ≤ B)
    (hs : ∀ a : ι → ℝ, (∀ i, |a i| ≤ 1) → UniformRegular R α m (fun i => a i • U i) →
      UniformRegular R α (m+1) (fun i => a i • U i)) : UniformRegular R α m U := by
  let M := build n R α m ℝ
  choose z hz using fun i => M.represent hr.low _ (hu i)
  suffices ∃ B : ℝ, ∀ i, ‖z i‖ ≤ B by
    obtain ⟨B,hB⟩ := this
    exact (UniformRegular.build_bound (z:=z) hB).congr hz
  let r (i : ι) := max 1 ‖z i‖
  let a (i : ι) := (r i)⁻¹
  let v (i : ι) := a i • z i
  have hr' (i : ι) : 1 ≤ r i := le_max_left _ _
  have hp (i : ι) : 0 < r i := one_pos.trans_le (hr' i)
  have ha (i : ι) : |a i| ≤ 1 := by
    rw [abs_of_pos (inv_pos.mpr (hp i))]
    exact inv_le_one_of_one_le₀ (hr' i)
  have he (i : ι) : EqOn (raw (M.store (v i))) (a i • U i) (disk n R) := by
    intro x hx
    simp [v,raw_smul,hz i hx]
  have hv (i : ι) : ‖v i‖ = a i * ‖z i‖ := by
    rw [show v i = a i • z i from rfl,norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr (hp i).le)]
  have hv' (i : ι) : ‖v i‖ ≤ 1 := by
    rw [hv]
    unfold a
    rw [inv_mul_le_iff₀ (hp i),mul_one]
    exact le_max_right _ _
  have hU := hs a ha ((UniformRegular.build_bound (z:=v) hv').congr he)
  have hk := UniformRegular.compact_range
    (UniformRegular.build_total (z:=v) hr (hU.lip.congr fun i => (he i).symm))
  by_contra h
  push Not at h
  choose i hi using fun j : ℕ => h ((j:ℝ)+1)
  obtain ⟨w,_,b,hb',ht⟩ := hk.tendsto_subseq (x:=fun j => v (i j))
    (fun j => subset_closure (mem_range_self _))
  have he' (j : ℕ) : ‖v (i j)‖ = 1 := by
    have hh : 1 ≤ ‖z (i j)‖ := (le_add_of_nonneg_left (Nat.cast_nonneg j)).trans (hi j).le
    rw [hv]
    unfold a r
    rw [max_eq_right hh,inv_mul_cancel₀ (one_pos.trans_le hh).ne']
  have hn : ‖w‖ = 1 :=
    tendsto_nhds_unique ht.norm (tendsto_const_nhds.congr fun j => (he' _).symm)
  have hr₀ : Tendsto (fun j => r (i j)) atTop atTop :=
    tendsto_atTop_mono (fun j => (le_add_of_nonneg_right one_pos.le).trans
      ((hi j).le.trans (le_max_right _ _))) tendsto_natCast_atTop_atTop
  have h₀ : Tendsto (fun j => a (i (b j))) atTop (𝓝 0) :=
    hr₀.inv_tendsto_atTop.comp hb'.tendsto_atTop
  obtain ⟨B,hB⟩ := hb
  have hz' : w = 0 := by
    apply M.inj hr.pos
    ext x
    rw [map_zero,← raw_coe,← raw_coe,raw_zero]
    have ht' := (raw_limit (M.store.continuous.continuousAt.tendsto.comp ht)).tendsto_at x.property
    apply tendsto_nhds_unique ht'
    have h₁ := h₀.mul_const B
    rw [zero_mul] at h₁
    refine squeeze_zero_norm (fun j => ?_) h₁
    change ‖raw (M.store (v (i (b j)))) x‖ ≤ a (i (b j)) * B
    rw [he _ x.property,Pi.smul_apply,norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr (hp _).le)]
    exact mul_le_mul_of_nonneg_left (hB _ _ x.property) (inv_nonneg.mpr (hp _).le)
  simp [hz'] at hn

end CapillaryLp.DiskSpace.LLN.Oblique
