import CapillaryLp.LocalDisk

/-! # Translations of fields on a smaller ball -/
noncomputable section

open Set Metric Filter Topology TauCeti
open scoped NNReal RealInnerProductSpace ContDiff

namespace CapillaryLp.DiskSpace.Interior

variable {n : ℕ} {R r : ℝ} {α β : ℝ≥0} {x y : E n}

variable {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y] {f : E n → Y}

theorem shift_mem (hy : ‖y‖ < R-r) (hx : x ∈ disk n r) : x+y ∈ disk n R := by
  rw [mem_disk]
  exact (norm_add_le _ _).trans (by linarith [mem_disk.mp hx])

theorem shift_near (hr : r < R) : ∀ᶠ y : E n in 𝓝 0, ‖y‖ < R-r :=
  continuous_norm.continuousAt.eventually (gt_mem_nhds (by simpa using sub_pos.mpr hr))

theorem translate_cont (hr : r < R) (hα : 0 < α) (hb : β < α)
    (hf : Holds α f (disk n R)) :
    ∃ F : E n → LocalH n r β Y, ContinuousAt F 0 ∧
      ∀ᶠ y in 𝓝 0, ∀ p : subball n r, F y p = f (p.val+y) := by
  obtain ⟨K,hK⟩ := hf
  let z := pack α (hK.continuousOn hα) hK
  have he (y : E n) : ∃ v : LocalH n r α Y, ‖v‖ ≤ ‖z‖ ∧
      (‖y‖ < R-r → ∀ p : subball n r, v p = f (p.val+y)) := by
    by_cases h : ‖y‖ < R-r
    · let g (p : subball n r) : disk n R := ⟨p.val+y,shift_mem h (subball_mem p)⟩
      have hl : LipschitzWith 1 g := LipschitzWith.of_dist_le_mul fun p q => by
        simp [g,Subtype.dist_eq]
      exact ⟨HolderSpace.compLipschitzL _ hl z,HolderSpace.norm_compLipschitzL_apply_le hl z,
        fun _ p => rfl⟩
    exact ⟨0,by simp,fun hh => (h hh).elim⟩
  choose v hv hv' using he
  refine ⟨fun y => HolderSpace.inclusionL hb.le (v y),?_,?_⟩
  · apply HolderSpace.tendsto_inclusionL_of_tendsto_toBoundedContinuousFunction hb
      (Eventually.of_forall hv)
    rw [BoundedContinuousFunction.tendsto_iff_tendstoUniformly,Metric.tendstoUniformly_iff]
    intro ε hε
    obtain ⟨δ,hδ,hd⟩ := Metric.uniformContinuousOn_iff.mp
      ((disk_compact n R).uniformContinuousOn_of_continuous (hK.continuousOn hα)) ε hε
    filter_upwards [shift_near hr,ball_mem_nhds (0:E n) hδ] with y hy hy'
    intro p
    change dist (v 0 p) (v y p) < ε
    have hz : ‖(0:E n)‖ < R-r := by simp [hr]
    rw [hv' _ hz,hv' _ hy]
    exact hd _ (shift_mem hz (subball_mem p)) _ (shift_mem hy (subball_mem p))
      (by simpa [dist_comm,dist_zero_left] using mem_ball_zero_iff.mp hy')
  · filter_upwards [shift_near hr] with y hy
    intro p
    rw [HolderSpace.inclusionL_apply,hv' _ hy]

theorem translate_smooth (ha : α ≤ 1) (hf : ContDiff ℝ ∞ f) (r : ℝ) :
    ∃ F : E n → LocalH n r α Y, ContDiffAt ℝ ∞ F 0 ∧
      ∀ᶠ y in 𝓝 0, ∀ p : subball n r, F y p = f (p.val+y) := by
  obtain ⟨b,hb⟩ := pack_c1 (R:=r) (n:=n) ha (f:=id) contDiffOn_id
  let A (y : E n) := b + HolderSpace.constL y
  have hA : ContDiff ℝ ∞ A := contDiff_const.add HolderSpace.constL.contDiff
  obtain ⟨hc,he⟩ := post_smooth (f:=A 0) (G:=f) fun _ => Eventually.of_forall fun _ => hf.contDiffAt
  refine ⟨fun y => restrictH (post f (A y)),restrictH.contDiff.contDiffAt.comp _
    (hc.comp _ hA.contDiffAt),?_⟩
  filter_upwards [hA.continuous.continuousAt.eventually he] with y hy
  intro p
  rw [restrictH_apply,hy]
  simp [A,hb]

end CapillaryLp.DiskSpace.Interior

