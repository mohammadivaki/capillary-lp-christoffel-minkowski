import CapillaryLp.Rotation
import CapillaryLp.JetBound

/-! # The norm of the rotated solution and continuity at lower Hölder exponents -/
noncomputable section

open Set Metric Filter Topology TauCeti
open scoped NNReal RealInnerProductSpace ContDiff

namespace CapillaryLp.DiskSpace

variable {n : ℕ} {R : ℝ} {α β : ℝ≥0} {x y : E n}

variable {T S : E n →L[ℝ] E n} {u : E n → ℝ}

theorem Ortho.solution (h : Ortho T) (hR : 0 < R) (hα : 0 < α) (v : Solution n R α) :
    ∃ z : Solution n R α, EqOn (lift z) (lift v ∘ T) (disk n R) ∧ ‖z‖ ≤ 2 * ‖v‖ := by
  let f (x : E n) := rotateJet T (raw v.val (T x))
  have hf : HolderOnWith ‖v‖₊ α f (disk n R) := by
    refine HolderOnWith.of_dist_le fun x hx y hy => (h.rotateJet_dist _ _).trans ?_
    have he := (raw_holder v.val).dist_le (h.mem hx) (h.mem hy)
    rw [h.dist_eq] at he
    exact he
  let F := pack α (hf.continuousOn hα) hf
  have hc := lift_c2 hR v
  have hj : IsJet F := by
    refine isJet_of_fields (h.reg hc) (h.robin hc (lift_robin hR _)) (h.even (lift_even _)) ?_
    intro p
    dsimp only [F,pack_apply,f]
    rw [raw_apply _ (h.mem p.2),jet_at hR,fderiv_comp _ (hc.diff (h.mem p.2)) T.differentiableAt,
      T.hasFDerivAt.fderiv,D2_linear _ (hc _ (h.mem p.2))]
    rfl
  let z : Solution n R α := ⟨F,hj⟩
  refine ⟨z,fun x hx => ?_,?_⟩
  · rw [lift_in _ hx,raw_apply _ hx,value_apply]
    change (rotateJet T (raw v.val (T x))).1 = _
    rw [raw_apply _ (h.mem hx),jet_at hR]
    rfl
  · rw [two_mul]
    exact pack_bound (hf.continuousOn hα) hf (norm_nonneg v) fun x hx =>
      (h.rotateJet_bound _).trans (raw_bound _ (h.mem hx))

theorem inclusion_tendsto_of_pointwise {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated]
    {f : ι → Solution n R α} {v : Solution n R α} {M : ℝ} (hR : 0 < R)
    (h : β < α) (hb : ∀ i, ‖f i‖ ≤ M)
    (hp : ∀ x ∈ disk n R, Tendsto (fun i => lift (f i) x) l (𝓝 (lift v x))) :
    Tendsto (fun i => inclusion h.le (f i)) l (𝓝 (inclusion h.le v)) := by
  apply tendsto_of_subseq_tendsto
  intro s hs
  obtain ⟨u,w,hw,hu⟩ := bounded_subsequence (u:=fun j => f (s j)) h (fun _ => hb _)
  have he : u = v := by
    apply solution_ext hR
    intro x hx
    have hl := (eval_limit hu ⟨x,hx⟩).fst_nhds
    simp only [jet_at hR] at hl
    exact tendsto_nhds_unique hl ((hp _ hx).comp (hs.comp hw.tendsto_atTop))
  exact ⟨w,he ▸ hu⟩

end CapillaryLp.DiskSpace

