import CapillaryLp.ZeroKernel
import Mathlib.Analysis.Calculus.BumpFunction.Normed

/-! # Separation of continuous densities by Robin test functions -/
noncomputable section

open Set Metric Filter Topology
open scoped RealInnerProductSpace ContDiff

namespace CapillaryLp

variable {n : ℕ} {R : ℝ} {u v : E n → ℝ} {x y : E n}

open MeasureTheory ConvexBody Matrix

variable {g f l m U W : E n → ℝ} {a b c t : ℝ} {k : ℕ}

theorem robin_test_pos (hR : 0 < R) (hf : ContinuousOn f (disk n R))
    (hx : x ∈ disk n R) (hp : 0 < f x) :
    ∃ g, C2 R g ∧ Robin R g ∧ 0 < integralPair R g f := by
  have ht := (hf _ hx).eventually (lt_mem_nhds hp)
  obtain ⟨s,hs,hn,hs'⟩ := mem_nhdsWithin.mp ht
  obtain ⟨y,hy,hy'⟩ := (_root_.mem_closure_iff.mp (disk_dense n hR hx)) s hs hn
  have hu : s ∩ interior (disk n R) ∈ 𝓝 y := (hs.inter isOpen_interior).mem_nhds ⟨hy,hy'⟩
  obtain ⟨r,hr,hb⟩ := nhds_basis_closedBall.mem_iff.mp hu
  let ψ : ContDiffBump y := ⟨r/2,r,half_pos hr,half_lt_self hr⟩
  have hh : tsupport ψ ⊆ s ∩ interior (disk n R) := by rw [ψ.tsupport_eq]; exact hb
  have hc : ContDiff ℝ 2 (ψ : E n → ℝ) := ψ.contDiff (n:=2)
  refine ⟨ψ,fun _ _ => hc.contDiffAt,?_,disk_integral_pos hR
    (hc.continuous.continuousOn.mul hf) ?_ (interior_subset hy') ?_⟩
  · intro z hz
    have hz' : z ∉ tsupport ψ := by
      intro h
      have hm := (hh h).2
      rw [disk,interior_closedBall _ hR.ne',mem_ball,dist_zero_right] at hm
      exact hz.not_lt hm
    rw [image_eq_zero_of_notMem_tsupport (fun h => hz' (tsupport_fderiv_subset ℝ h)),
      image_eq_zero_of_notMem_tsupport hz']
    rfl
  · intro z hz
    by_cases hz' : z ∈ tsupport ψ
    · exact mul_nonneg ψ.nonneg (show 0 < f z from hs' ⟨(hh hz').1,hz⟩).le
    rw [image_eq_zero_of_notMem_tsupport hz',zero_mul]
  exact mul_pos (ψ.pos_of_mem_ball (mem_ball_self hr)) (hs' ⟨hy,interior_subset hy'⟩)

theorem robin_test_zero (hR : 0 < R) (hf : ContinuousOn f (disk n R))
    (ht : ∀ g, C2 R g → Robin R g → integralPair R g f = 0) : EqOn f 0 (disk n R) := by
  intro x hx
  change f x = 0
  rcases lt_trichotomy (f x) 0 with h|h|h
  · obtain ⟨g,hg,hr,hp⟩ := robin_test_pos hR hf.neg hx (neg_pos.mpr h)
    have he := ht g hg hr
    simp only [integralPair,Pi.neg_apply,mul_neg,integral_neg] at he hp
    linarith
  · exact h
  obtain ⟨g,hg,hr,hp⟩ := robin_test_pos hR hf hx h
  exact False.elim (hp.ne' (ht g hg hr))

end CapillaryLp

