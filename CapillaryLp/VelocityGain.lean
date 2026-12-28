import CapillaryLp.Velocity

/-! # The value of a rotated solution has one more parameter derivative -/
noncomputable section

open Set Metric Filter Topology TauCeti
open scoped NNReal RealInnerProductSpace ContDiff

namespace CapillaryLp.DiskSpace

variable {n : ℕ} {R : ℝ} {α β : ℝ≥0} {x y : E n}

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] {m : ℕ}
    {U : X → Solution n R α} {O : X → End n} {u : E n → ℝ}
    {v : Solution n R α} {b : H n R α (E n)} {t : X} {T : End n}

def angularDerivative (b : H n R α (E n)) (U : X → Solution n R α) (O : X → End n) (t : X) :=
  velocity b (U t) ∘L (ContinuousLinearMap.compL ℝ (E n) (E n) (E n)
    (transposeEnd n (O t)) ∘L fderiv ℝ O t)

theorem angularDerivative_reg (h : Motion O) (hc : ContDiffAt ℝ (m : WithTop ℕ∞) U 0)
    (b : H n R α (E n)) :
    ContDiffAt ℝ (m : WithTop ℕ∞) (angularDerivative b U O) 0 := by
  have ho := h.smooth.of_le (by simp : (m:WithTop ℕ∞) ≤ ∞)
  have he := (transposeEnd n).contDiff.contDiffAt.comp 0 ho
  have hd := h.smooth.fderiv_right (by simp : (m:WithTop ℕ∞) + 1 ≤ ∞)
  exact (((velocity_smooth b).of_le (by simp : (m:WithTop ℕ∞) ≤ ∞)).contDiffAt.comp 0 hc).clm_comp
    (((ContinuousLinearMap.compL ℝ (E n) (E n) (E n)).contDiff.contDiffAt.comp 0 he).clm_comp hd)

theorem motion_deriv (hR : 0 < R) (hu : C2 R u) (h : Motion O)
    (he : ∀ᶠ t in 𝓝 0, EqOn (lift (U t)) (u ∘ (O t)) (disk n R))
    (hb : ∀ p : disk n R, b p = p) :
    ∀ᶠ t in 𝓝 0, ∀ p : disk n R, HasFDerivAt (fun r => value (U r) p)
      (HolderSpace.evalCLM p ∘L angularDerivative b U O t) t := by
  filter_upwards [h.orthogonal,diff_near h.smooth,eventually_eventually_nhds.mpr he] with t ht hd ht'
  intro p
  let L : End n →L[ℝ] E n := ContinuousLinearMap.apply ℝ _ (p:E n)
  have hh := (hu.diff (ht.mem p.2)).hasFDerivAt.comp (f:=fun r => O r p) t
    (L.hasFDerivAt.comp t hd.hasFDerivAt)
  have heq : HolderSpace.evalCLM p ∘L angularDerivative b U O t =
      fderiv ℝ u (O t p) ∘L (L ∘L fderiv ℝ O t) := by
    ext z
    exact velocity_rotated hR hb ht ht'.self_of_nhds hu (fderiv ℝ O t z) p
  rw [heq]
  refine hh.congr_of_eventuallyEq ?_
  filter_upwards [ht'] with r hr
  rw [value_apply,jet_at hR]
  exact hr p.2

theorem motion_gain (hR : 0 < R) (ha : α ≤ 1) (hu : C2 R u) (h : Motion O)
    (he : ∀ᶠ t in 𝓝 0, EqOn (lift (U t)) (u ∘ (O t)) (disk n R))
    (hc : ContDiffAt ℝ (m:WithTop ℕ∞) U 0) :
    ContDiffAt ℝ (m+1:WithTop ℕ∞) (fun t => value (U t)) 0 := by
  obtain ⟨b,hb⟩ := pack_c1 (R:=R) (n:=n) ha (f:=id) contDiffOn_id
  exact holder_succ (angularDerivative_reg h hc b) (motion_deriv hR hu h he hb)

end CapillaryLp.DiskSpace

