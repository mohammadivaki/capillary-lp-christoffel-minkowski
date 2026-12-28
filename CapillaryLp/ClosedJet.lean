import CapillaryLp.CompactJets
import CapillaryLp.Disk
import CapillaryLp.Rim

/-! # The mixed radial derivative on the boundary -/
noncomputable section

open Set Metric Filter Topology TauCeti
open scoped NNReal RealInnerProductSpace ContDiff

namespace CapillaryLp.DiskSpace

variable {n : ℕ} {R : ℝ} {α β : ℝ≥0} {x y : E n}

structure JetOn (R : ℝ) (u : E n → ℝ) (G : E n → Form n) (B : E n → Bil n) : Prop where
  first : ∀ x ∈ disk n R, HasFDerivWithinAt u (G x) (disk n R) x
  second : ∀ x ∈ disk n R, HasFDerivWithinAt G (B x) (disk n R) x
  cont : ContinuousOn B (disk n R)
  robin : ∀ x, ‖x‖ = R → G x x = u x

variable {u : E n → ℝ} {G : E n → Form n} {B : E n → Bil n}

theorem solution_jet (v : Solution n R α) :
    JetOn R (raw (value v)) (raw (grad v)) (raw (hess v)) :=
  ⟨(jet v).first,(jet v).second,raw_cont _,(jet v).robin⟩

theorem of_c2 (hu : C2 R u) (hr : Robin R u) : JetOn R u (fderiv ℝ u) (D2 u) :=
  ⟨fun _ hx => (hu.diff hx).hasFDerivAt.hasFDerivWithinAt,
   fun _ hx => (hu.diffD hx).hasFDerivAt.hasFDerivWithinAt,
   fun x hx => (((hu x hx).fderiv_right (m:=1) (by norm_num)).fderiv_right
     (m:=0) (by norm_num)).continuousAt.continuousWithinAt,hr⟩

theorem JetOn.cd (h : JetOn R u G B) (hR : 0 < R) : ContDiffOn ℝ 2 u (disk n R) := by
  have H := disk_unique n hR
  apply (contDiffOn_succ_iff_hasFDerivWithinAt_of_uniqueDiffOn (n:=1) H).mpr
  refine ⟨by simp,G,?_,h.first⟩
  apply (contDiffOn_succ_iff_hasFDerivWithinAt_of_uniqueDiffOn (n:=0) H).mpr
  exact ⟨by simp,B,contDiffOn_zero.mpr h.cont,h.second⟩

theorem JetOn.symm (h : JetOn R u G B) (hR : 0 < R) (hx : x ∈ disk n R) (a b : E n) :
    B x a b = B x b a := by
  have hc (p q : E n) : ContinuousOn (fun z => B z p q) (disk n R) :=
    (h.cont.clm_apply continuousOn_const).clm_apply continuousOn_const
  refine disk_eq_of_ball_eq hR (hc a b) (hc b a) ?_ hx
  intro z hz
  have hn : disk n R ∈ 𝓝 z := mem_of_superset (isOpen_ball.mem_nhds hz) ball_subset_closedBall
  have hd := ((h.cd hR).contDiffAt hn).isSymmSndFDerivAt (by simp) a b
  have he : fderiv ℝ u =ᶠ[𝓝 z] G := by
    filter_upwards [isOpen_ball.mem_nhds hz] with y hy
    exact ((h.first y (ball_subset_closedBall hy)).hasFDerivAt
      (mem_of_superset (isOpen_ball.mem_nhds hy) ball_subset_closedBall)).fderiv
  have hb : fderiv ℝ (fderiv ℝ u) z = B z :=
    (he.fderiv_eq).trans ((h.second z (ball_subset_closedBall hz)).hasFDerivAt hn).fderiv
  rw [hb] at hd
  exact hd

theorem JetOn.cross (h : JetOn R u G B) (hR : 0 < R) (hx : ‖x‖ = R)
    {a : E n} (ha : ⟪x,a⟫ = 0) : B x a x = 0 := by
  have hr (t : ℝ) := rim_mem hR hx ha t
  have hm (t : ℝ) := mem_disk.mpr (hr t).le
  have hd := rim_deriv hR x a
  have hu := (h.first _ (hm 0)).comp_hasDerivAt 0 hd (Eventually.of_forall hm)
  have hg := (h.second _ (hm 0)).comp_hasDerivAt 0 hd (Eventually.of_forall hm)
  have he := hu.unique ((hg.clm_apply hd).congr_of_eventuallyEq
    (Eventually.of_forall fun t => (h.robin _ (hr t)).symm))
  simp only [rim_zero hR,Function.comp_apply] at he
  linarith

end CapillaryLp.DiskSpace

