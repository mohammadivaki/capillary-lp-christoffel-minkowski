import CapillaryLp.PowerData

/-! # Smooth dependence on the exponent, including both endpoints -/
noncomputable section

open Set Metric Filter Topology TauCeti
open scoped NNReal RealInnerProductSpace ContDiff

namespace CapillaryLp.DiskSpace

variable {n : ℕ} {R : ℝ} {α β : ℝ≥0} {x y : E n}

variable {k : ℕ} {a p q θ : ℝ} {φ : E n → ℝ} {w₀ u v : Solution n R α} {G : ℝ → Target n R α}

theorem power_regular (hR : 0 < R) (hα : 0 < α) (ha : α < 1)
    (hk : 1 ≤ k) (hkn : k < n) (hpk : p < k+1)
    (hφ : Smooth R φ) (hpos : Positive R φ) (he : EvenOn R φ)
    {V : ℝ → Solution n R α} (hV : ∀ q ∈ Icc 1 p, Solves R k q (psi k p φ q) (lift (V q))) :
    ContDiffOn ℝ ∞ V (Icc 1 p) := by
  obtain ⟨G,hG,hg⟩ := power_data hR ha.le hkn.le hφ hpos he p
  obtain ⟨b,hb⟩ := exists_model (R:=R) n ha.le
  let P (t : ℝ) := ((t-1,b),G t)
  intro t ht
  have ht' := hV t ht
  let z : Argument n R α := ((t-1,b),V t)
  have hc : curvature k z = G t := by
    refine Subtype.ext (HolderSpace.ext fun l => ?_)
    rw [hg _ ht]
    exact (level_of_eq hR hkn.le (psi_pos hpos k p t) ht' (fun _ _ => rfl)).curv hR hb _
  have hi : RegularInput k z := by
    refine ⟨⟨ht'.cap,ht'.pos⟩,strict_of_eq hR (model_cap n R) (model_positive n hR) hb,
      sub_nonneg.mpr ht.1,?_⟩
    change t - 1 < k
    linarith only [ht.2,hpk]
  obtain ⟨H,hH,_,hh,_⟩ := hi.branch hR hα ha hk hkn
  have heq : (z.1,curvature k z) = P t := by rw [hc]
  rw [heq] at hH hh
  have hP : ContDiffAt ℝ ∞ P t := ((contDiffAt_id.sub contDiffAt_const).prodMk
    contDiffAt_const).prodMk (hG _ ht)
  refine (hH.comp t hP).contDiffWithinAt.congr_of_eventuallyEq_of_mem ?_ ht
  filter_upwards [mem_nhdsWithin_of_mem_nhds (hP.continuousAt.eventually hh),
    self_mem_nhdsWithin] with q hq hq'
  have hu : Solves R k q (psi k p φ q) (lift (H (P q))) := by
    apply hq.1.solves hR hkn.le hb
    intro l
    have hu : curvature k ((q-1,b),H (P q)) = G q := hq.2
    rw [hu,hg _ hq']
  exact solution_ext hR ((hV q hq').unique_even hu hR hk hkn hq'.1 (hq'.2.trans_lt hpk)
    (lift_even _) (lift_even _))

theorem section_6_branch (hk : 1 ≤ k) (hkn : k < n) (hp : 1 < p) (hpk : p < k+1)
    (hθ : Acute θ) (hφ : Admissible θ k p φ) (hα : 0 < α) (ha : α < 1) :
    ∃ V : ℝ → Solution n (Real.tan θ) α, ContDiffOn ℝ ∞ V (Icc 1 p) ∧
      ∀ q ∈ Icc 1 p, Solves (Real.tan θ) k q (psi k p φ q) (lift (V q)) := by
  have hex (q : ℝ) : ∃ v : Solution n (Real.tan θ) α,
      q ∈ Icc 1 p → Solves (Real.tan θ) k q (psi k p φ q) (lift v) := by
    by_cases h : q ∈ Icc 1 p
    · obtain ⟨v,hv⟩ := power_exists hk hkn hp hpk hθ hφ ha.le h
      exact ⟨_,fun _ => hv⟩
    exact ⟨0,fun h' => (h h').elim⟩
  choose V hV using hex
  exact ⟨V,power_regular hθ.tan_pos hα ha hk hkn hpk hφ.smooth hφ.pos hφ.even hV,hV⟩

end CapillaryLp.DiskSpace

