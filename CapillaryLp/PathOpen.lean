import CapillaryLp.Continuation

/-! # Openness of the parameter set -/
noncomputable section

open Set Metric Filter Topology TauCeti
open scoped NNReal RealInnerProductSpace ContDiff

namespace CapillaryLp.DiskSpace

variable {n : ℕ} {R : ℝ} {α β : ℝ≥0} {x y : E n}
variable {k : ℕ} {a p q δ t : ℝ} {S : Set ℝ} {Q : ℝ → ℝ} {Φ : ℝ → E n → ℝ}
    {φ g f : E n → ℝ} {v w₀ : Solution n R α}

theorem target_eq {G : Target n R α} (hR : 0 < R)
    (hw : EqOn (lift w₀) (model R) (disk n R))
    (hv : Level k a g v) (he : ∀ x : disk n R, G.val x = g x) :
    curvature k ((a,w₀),v) = G :=
  Subtype.ext (HolderSpace.ext fun x => (hv.curv hR hw x).trans (he x).symm)

theorem Continuation.local_exists (h : Continuation R k p Q Φ) (hR : 0 < R)
    (hk : 1 ≤ k) (hkn : k < n) (hp : p < k+1) (ht : t ∈ solvable R k Q Φ) :
    ∀ᶠ s in 𝓝 t, s ∈ Icc (0:ℝ) 1 → s ∈ solvable R k Q Φ := by
  obtain ⟨α,hα,ha⟩ := exists_between (zero_lt_one : (0:ℝ≥0) < 1)
  obtain ⟨w₀,hw⟩ := exists_model (R:=R) n ha.le
  obtain ⟨G,hG,hg⟩ := h.family hkn.le ha.le
  obtain ⟨u,hu,he,hs⟩ := ht.2
  obtain ⟨v,hv⟩ := bundle_c3 ha.le (fun _ _ =>
    (hu.of_le (by simp : (3:WithTop ℕ∞) ≤ ∞)).contDiffAt) hs.cap.robin he
  let z : Argument n R α := ((Q t - 1,w₀),v)
  have heq : curvature k z = G t := target_eq hR hw
    (level_of_eq hR hkn.le (h.pos _ ht.1) hs hv) (hg t ht.1)
  have hi : RegularInput k z := by
    refine ⟨strict_of_eq hR hs.cap hs.pos hv,strict_of_eq hR (model_cap n R)
      (model_positive n hR) hw,sub_nonneg.mpr (h.range _ ht.1).1,?_⟩
    change Q t - 1 < k
    linarith [(h.range _ ht.1).2]
  obtain ⟨H,_,_,hh,_⟩ := hi.branch hR hα ha hk hkn
  let P (s : ℝ) := ((Q s - 1,w₀),G s)
  have hc : ContinuousAt P t := ((h.smooth.continuous.continuousAt.sub continuousAt_const).prodMk
    continuousAt_const).prodMk (hG _ ht.1).continuousAt
  have hp' : Tendsto P (𝓝 t) (𝓝 (z.1,curvature k z)) := by rw [heq]; exact hc.tendsto
  filter_upwards [hp'.eventually hh] with s h'
  intro hs'
  refine ⟨hs',h.attained hR hk hkn hp hα ha.le hs'
    (strict_level hR hw h'.1 (weight_pos hkn.le (h.pos _ hs') _) ?_)⟩
  intro x
  have hx : curvature k ((Q s-1,w₀),H (P s)) = G s := h'.2
  rw [hx,hg _ hs']

theorem Continuation.right (h : Continuation R k p Q Φ) (hR : 0 < R)
    (hk : 1 ≤ k) (hkn : k < n) (hp : p < k+1)
    (ht : t ∈ solvable R k Q Φ ∩ Ico 0 1) : solvable R k Q Φ ∈ 𝓝[>] t := by
  have he := h.local_exists hR hk hkn hp ht.1
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds ht.2.2),
    he.filter_mono nhdsWithin_le_nhds] with s hs h1 hh
  exact hh ⟨ht.2.1.trans (le_of_lt hs),le_of_lt h1⟩

end CapillaryLp.DiskSpace

