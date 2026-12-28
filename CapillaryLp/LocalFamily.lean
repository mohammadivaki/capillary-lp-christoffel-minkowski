import CapillaryLp.Encode
import CapillaryLp.LocalDerivative

/-! # A smooth extension of the boundary data for all small translations -/
noncomputable section

open Set Metric Filter Topology TauCeti
open scoped NNReal RealInnerProductSpace ContDiff

namespace CapillaryLp.DiskSpace.Interior

variable {n : ℕ} {R r : ℝ} {α β : ℝ≥0} {x y : E n}

open Matrix
open scoped Matrix.Norms.Elementwise

variable {k : ℕ} {a : ℝ} {u f g : E n → ℝ} {v : Solution n R α} {z : LocalH n r β (Record n)}

theorem outside_data (hR : 0 < R)
    (hu : ∀ x ∈ disk n R, x ≠ 0 → ContDiffWithinAt ℝ ∞ u (disk n R) x) :
    ∃ f : E n → ℝ, ContDiff ℝ ∞ f ∧
      ∀ᶠ y in 𝓝 0, ∀ x, ‖x‖ = R/2 → u (x+y) = f (x+y) := by
  let χ : ContDiffBump (0:E n) := ⟨R/8,R/4,by positivity,by linarith⟩
  let v (x : E n) := (1-χ x) * u x
  have hc : ContDiffOn ℝ ∞ v (disk n R) := by
    intro x hx
    by_cases hn : x = 0
    · subst x
      apply ContDiffAt.contDiffWithinAt
      apply (contDiffAt_const (c:=(0:ℝ))).congr_of_eventuallyEq
      filter_upwards [χ.eventuallyEq_one] with y hy
      simp [v,hy]
    exact (contDiffWithinAt_const.sub χ.contDiffWithinAt).mul (hu x hx hn)
  obtain ⟨f,hf,he⟩ := extend_disk hR hc
  refine ⟨f,hf,?_⟩
  filter_upwards [ball_mem_nhds (0:E n) (by positivity : 0 < R/4)] with y hy
  intro x hx
  have hy' := mem_ball_zero_iff.mp hy
  have h₁ := norm_add_le x y
  have h₂ := norm_sub_le (x+y) y
  rw [add_sub_cancel_right] at h₂
  have hi : x+y ∈ disk n R := mem_disk.mpr (by linarith)
  have hz : χ (x+y) = 0 := χ.zero_of_le_dist (by
    rw [dist_zero_right]; change R/4 ≤ _; linarith)
  simp only [he hi,v,hz,sub_zero,one_mul]

theorem fields_smooth (hg : ContDiff ℝ ∞ g) (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (fields g f) := by
  have hw : ContDiff ℝ ∞ (D2 (w (n:=n))) :=
    (w_smooth.fderiv_right (m:=∞) (by simp)).fderiv_right (by simp)
  have hh : ContDiff ℝ ∞ (D2 f) :=
    (hf.fderiv_right (m:=∞) (by simp)).fderiv_right (by simp)
  exact (hg.prodMk hw).prodMk (hf.prodMk hh)

theorem fields_holds (hR : 0 < R) (ha : α ≤ 1) (hg : ContDiff ℝ ∞ g)
    (v : Solution n R α) : Holds α (fields g (lift v)) (disk n R) := by
  have hc := (fields_smooth hg (model_smooth (n:=n) R)).fst.of_le
    (by simp : (1:WithTop ℕ∞) ≤ ∞)
  exact (holds_c1 ha (disk_compact _ _) (fun _ _ => hc.contDiffAt)).prod
    ((lift_holds _).prod (D2_holds hR _))

theorem fields_diff (hR : 0 < R) (hb : β < α) (ha : α ≤ 1) (v : Solution n R α)
    (hf : ContDiff ℝ ∞ f) (g : E n → ℝ)
    (he : ∀ᶠ y in 𝓝 0, ∀ x, ‖x‖ = R/2 → lift v (x+y) = f (x+y))
    {B W : E n → LocalH n (R/2) β (Record n)}
    (hB : ∀ᶠ y in 𝓝 0, ∀ p : subball n (R/2), B y p = fields g f (p.val+y))
    (hW : ∀ᶠ y in 𝓝 0, ∀ p : subball n (R/2), W y p = fields g (lift v) (p.val+y)) :
    ∀ᶠ y in 𝓝 0, ∃ z, B y + encode (hb.le.trans ha) z = W y := by
  filter_upwards [he,hB,hW,shift_near (half_lt_self hR)] with y hy hb' hw hy'
  obtain ⟨q,hq⟩ := shift_encode (lift_cd hR v) hf (half_pos hR) ha hb.le (D2_holds hR v) hy' hy
  refine ⟨q,HolderSpace.ext fun p => ?_⟩
  rw [HolderSpace.add_apply,hb',hw,hq]
  simp [fields]

end CapillaryLp.DiskSpace.Interior

