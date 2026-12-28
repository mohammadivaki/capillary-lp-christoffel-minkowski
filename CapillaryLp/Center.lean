import CapillaryLp.LocalInvertible
import CapillaryLp.LocalFamily
import CapillaryLp.AffineImplicit

/-! # Smoothness at the pole by translation of the interior Dirichlet problem -/
noncomputable section

open Set Metric Filter Topology TauCeti
open scoped NNReal RealInnerProductSpace ContDiff

namespace CapillaryLp.DiskSpace.Interior

variable {n : ℕ} {R r : ℝ} {α β : ℝ≥0} {x y : E n}

open Matrix
open scoped Matrix.Norms.Elementwise

variable {k : ℕ} {a : ℝ} {u f g : E n → ℝ} {v : Solution n R α} {z : LocalH n r β (Record n)}

theorem center (hR : 0 < R) (hk : 1 ≤ k) (hkn : k < n)
    (hα : 0 < α) (ha : α ≤ 1) (hp : 0 ≤ a)
    (h : Level k a g v) (hg : ContDiff ℝ ∞ g) :
    ContDiffAt ℝ ∞ (lift v) 0 := by
  obtain ⟨β,hβ,hb⟩ := exists_between hα
  have hr := half_lt_self hR
  obtain ⟨f,hf,he⟩ := outside_data hR (fun _ hx hn =>
    h.noncentral hR hk hkn hg.contDiffOn hα ha hx hn)
  have hc := fields_holds hR ha hg v
  obtain ⟨W,hW,hW'⟩ := translate_cont hr hα hb hc
  obtain ⟨B,hB,hB'⟩ := translate_smooth (hb.le.trans ha) (fields_smooth hg hf) (R/2)
  have hz (p : subball n (R/2)) : W 0 p = fields g (lift v) p :=
    by simpa using hW'.self_of_nhds p
  obtain ⟨hG,hG'⟩ := equation_smooth (z:=W 0) k a h.pos (hc.cont hα)
    (fun p => ⟨_,mem_large hr.le p,(hz p).symm⟩)
  have hl := linearized_elliptic hR hk hkn hα ha hp h
  have hi : (localD k a (W 0) (hb.le.trans ha)).IsInvertible := by
    refine hl.inv (by omega) hr.le hβ hb ha ?_
    intro q p
    exact localD_apply hkn.le hr.le _ h.pos (hc.cont hα) hz q q.val.extend_apply p
  have hw : ∀ᶠ y in 𝓝 0, post (equation k a) (W y) = 0 := by
    filter_upwards [hW.eventually hG',shift_near hr,hW'] with y hy hy' hw
    refine HolderSpace.ext fun p => ?_
    rw [hy p,hw p,HolderSpace.zero_apply]
    exact equation_level h (shift_mem hy' (subball_mem p))
  have hs : ContDiffAt ℝ ∞ W 0 :=
    affine_implicit hB hW hG (L:=encode (hb.le.trans ha)) hi
      (fields_diff hR hb ha v hf g he hB' hW') hw
  let p : subball n (R/2) := ⟨0,mem_ball_self (half_pos hR)⟩
  have hd : ContDiffAt ℝ ∞ (fun t => W t p) 0 :=
    (HolderSpace.evalCLM (Y:=Record n) p).contDiff.contDiffAt.comp 0 hs
  refine hd.snd.fst.congr_of_eventuallyEq ?_
  filter_upwards [hW'] with t ht
  simp [ht p,fields,p]

end CapillaryLp.DiskSpace.Interior

