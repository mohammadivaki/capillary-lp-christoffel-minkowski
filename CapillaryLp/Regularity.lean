import CapillaryLp.Center
import CapillaryLp.FullRank

/-! # Smoothness and strict convexity of a limit on the positive level set -/
noncomputable section

open Set Metric Filter Topology TauCeti
open scoped NNReal RealInnerProductSpace ContDiff

namespace CapillaryLp.DiskSpace

variable {n : ℕ} {R : ℝ} {α β : ℝ≥0} {x y : E n}

variable {k : ℕ} {a : ℝ} {g : E n → ℝ} {v : Solution n R α}

variable {p : ℝ} {φ : E n → ℝ}

theorem Level.replace (h : Level k a g v) {g' : E n → ℝ}
    (he : EqOn g' g (disk n R)) : Level k a g' v :=
  ⟨h.convex,h.pos,fun _ hx => (h.rhs _ hx).trans_eq (he hx).symm,
    fun _ hx => by rw [he hx,h.eq _ hx]⟩

theorem Level.smooth (h : Level k a g v) (hR : 0 < R) (hk : 1 ≤ k) (hkn : k < n)
    (hα : 0 < α) (ha : α ≤ 1) (hp : 0 ≤ a)
    (hg : ContDiffOn ℝ ∞ g (disk n R)) :
    ContDiffOn ℝ ∞ (lift v) (disk n R) := by
  intro x hx
  by_cases hn : x = 0
  · subst x
    obtain ⟨f,hf,he⟩ := extend_disk hR hg
    exact (Interior.center hR hk hkn hα ha hp (h.replace he) hf).contDiffWithinAt
  exact h.noncentral hR hk hkn hg hα ha hx hn

theorem smooth_weight (hk : k ≤ n) (hφ : Smooth R φ) (a : ℝ) :
    ContDiffOn ℝ ∞ (weight k a φ) (disk n R) := by
  intro x hx
  have he : weight k a φ = fun y =>
      (w y ^ (n + 2))⁻¹ * φ y / ((n.choose k : ℝ) * w y ^ a) := by
    funext y
    rw [weight,det_Hess_w]
  rw [he]
  have hw : ContDiffAt ℝ ∞ w x := w_smooth.contDiffAt
  have hp := w_pos x
  have hn := Nat.choose_pos hk
  exact ((((hw.pow _).inv (by positivity)).mul (hφ _ hx)).div
    (contDiffAt_const.mul (hw.rpow contDiffAt_const hp.ne')) (by positivity)).contDiffWithinAt

theorem Level.solution (h : Level k (p-1) (weight k (p-1) φ) v) (hR : 0 < R)
    (hk : 1 ≤ k) (hkn : k < n) (hα : 0 < α) (ha : α ≤ 1)
    (hp : 1 ≤ p)
    (hφ : Smooth R φ) (hpos : Positive R φ)
    (hf : ConvexDatum R (CapillaryLp.lift (transform k p φ))) :
    ∃ u, ContDiff ℝ ∞ u ∧ EvenOn R u ∧ Solves R k p φ u ∧ EqOn u (lift v) (disk n R) := by
  obtain ⟨u,hu,he⟩ := extend_disk hR (h.smooth hR hk hkn hα ha
    (sub_nonneg.mpr hp) (smooth_weight hkn.le hφ _))
  have h4 : C4 R u := fun _ _ => (hu.of_le (by simp : (4:WithTop ℕ∞) ≤ ∞)).contDiffAt
  have h2 := h4.c3.c2
  have hc := lift_c2 hR v
  have hv := disk_Hess_eq hR h2 hc he
  have hu' : Positive R u := fun _ hx => (h.pos _ hx).trans_eq (he hx).symm
  have hr : ConvexRobin R u := by
    refine ⟨h4.c3,?_,?_⟩
    · intro x hx
      have hy := mem_disk.mpr hx.le
      rw [disk_deriv_eq hR hy (h2.diff hy) (hc.diff hy) he,he hy,lift_robin hR _ x hx]
    · intro x hx b
      rw [← form_Hess (h2 x hx),hv hx,form_Hess (hc x hx)]
      exact h.convex _ hx _
  have hq (x : E n) (hx : x ∈ disk n R) : sigma k u x = support u x ^ (p-1) * φ x := by
    apply (equation_iff hkn.le (hu' x hx)).mpr
    have hh : area k u x = area k (lift v) x := by rw [area,area,mixedHess,mixedHess,hv hx]
    rw [hh,h.eq _ hx,he hx,mul_div_cancel_right₀ _ (Real.rpow_pos_of_pos (h.pos _ hx) _).ne']
  have ht := rank_equation hR hk hkn hp hpos hf h4 hu' hr hq
  refine ⟨u,hu,?_,⟨ht.cap,hu',hq⟩,he⟩
  intro x hx
  rw [he (show -x ∈ disk n R by simpa using hx),he hx,lift_even v _ hx]

end CapillaryLp.DiskSpace

