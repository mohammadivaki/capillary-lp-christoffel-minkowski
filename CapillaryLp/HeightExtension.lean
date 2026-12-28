import CapillaryLp.LocalSecondForm
import CapillaryLp.Radius

/-! # The extension of a cap across the contact line -/
noncomputable section

open Set Metric Filter Topology
open scoped RealInnerProductSpace ContDiff

namespace CapillaryLp

variable {n : ℕ} {R : ℝ} {u v : E n → ℝ} {x y : E n}

variable {S T Ω : Set (E n)} {F G : E n → E n} {f g : E n → ℝ} {θ : ℝ} {k : ℕ}

open MeasureTheory

variable {p : ℝ} {φ s : E n → ℝ} {Γ : Set (E (n+1))} {X : E n → Space n}

variable {K : Solid (n+1)} {q d e₀ : E (n+1)} {ν : E (n+1) → E (n+1)}

theorem radial_height_decrease {r : ℝ} (hr : r < 1)
    (hu : ∀ t ∈ Icc r 1, ContDiffAt ℝ 2 u (t • y) ∧ 0 < D2 u (t • y) y (t • y)) :
    height u y < height u (r • y) := by
  let f (t : ℝ) := height u (t • y)
  let g (t : ℝ) := -D2 u (t • y) y (t • y)
  have he (t : ℝ) (ht : t ∈ Icc r 1) : HasDerivAt f (g t) t := by
    have hh := (height_diff (hu _ ht).1).hasFDerivAt.comp_hasDerivAt t
      ((hasDerivAt_id' t).smul_const y)
    simp only [one_smul,D_height (hu _ ht).1] at hh
    exact hh
  obtain ⟨t,ht,heq⟩ := exists_hasDerivAt_eq_slope f g hr
    (fun s hs => (he _ hs).continuousAt.continuousWithinAt)
    (fun _ hs => he _ (Ioo_subset_Icc_self hs))
  have hg : g t < 0 := neg_lt_zero.mpr (hu _ (Ioo_subset_Icc_self ht)).2
  rw [heq,div_lt_iff₀ (sub_pos.mpr hr),zero_mul,sub_neg] at hg
  simpa [f] using hg

theorem Cap.cut_near (hu : Cap R u) (hR : 0 < R) (hx : x ∈ disk n R) :
    ∀ᶠ y in 𝓝 x, 0 ≤ height u y → y ∈ disk n R := by
  rcases (mem_disk.mp hx).lt_or_eq with hi|hr
  · filter_upwards [closedBall_mem_nhds_of_mem (mem_ball_zero_iff.mpr hi)] with y hy
    exact fun _ => hy
  have hn : x ≠ 0 := norm_pos_iff.mp (by rwa [hr])
  have ht : Tendsto (fun p : ℝ × E n => p.1 • p.2) (𝓝 (1,x)) (𝓝 x) := by
    have hc : Continuous (fun p : ℝ × E n => p.1 • p.2) := by fun_prop
    simpa using hc.tendsto (1,x)
  have hc : Tendsto (fun p : ℝ × E n => D2 u (p.1 • p.2) p.2 (p.1 • p.2))
      (𝓝 (1,x)) (𝓝 (D2 u x x x)) :=
    by
      have hd : ContinuousAt (fun p : ℝ × E n => D2 u (p.1 • p.2)) (1,x) := by
        unfold ContinuousAt
        simp only [one_smul]
        exact (cd2_D2_cont (hu.reg _ hx)).tendsto.comp ht
      have hh : ContinuousAt (fun p : ℝ × E n => D2 u (p.1 • p.2) p.2 (p.1 • p.2)) (1,x) :=
        (hd.clm_apply continuousAt_snd).clm_apply (continuousAt_fst.smul continuousAt_snd)
      simpa only [one_smul] using hh.tendsto
  have he : ∀ᶠ p : ℝ × E n in 𝓝 (1,x), ContDiffAt ℝ 2 u (p.1 • p.2) ∧
      0 < D2 u (p.1 • p.2) p.2 (p.1 • p.2) :=
    (ht.eventually ((hu.reg _ hx).eventually (by simp))).and
      (hc.eventually (lt_mem_nhds (hu.pos _ hx _ hn)))
  obtain ⟨ε,hε,hb⟩ := Metric.mem_nhds_iff.mp he
  have hl : Tendsto (fun y : E n => R / ‖y‖) (𝓝 x) (𝓝 1) := by
    have hh : ContinuousAt (fun y => R / ‖y‖) x :=
      continuousAt_const.div continuousAt_id.norm (norm_ne_zero_iff.mpr hn)
    simpa only [hr,div_self hR.ne'] using hh.tendsto
  filter_upwards [Metric.ball_mem_nhds x hε,hl.eventually
    (lt_mem_nhds (sub_lt_self (1:ℝ) hε))] with y hy hr'
  intro hz
  by_contra hm
  have hy' := lt_of_not_ge (mt mem_disk.mpr hm)
  have hp := hR.trans hy'
  have ha := (div_lt_one hp).mpr hy'
  have hs : ‖(R / ‖y‖) • y‖ = R := by
    rw [norm_smul,Real.norm_of_nonneg (div_nonneg hR.le hp.le),div_mul_cancel₀ _ hp.ne']
  have hh := radial_height_decrease (y:=y) (u:=u) ha (by
    intro t ht
    apply hb (show (t,y) ∈ ball (1,x) ε from ?_)
    rw [mem_ball,Prod.dist_eq,max_lt_iff]
    refine ⟨?_,mem_ball.mp hy⟩
    change 1 - ε < R / ‖y‖ at hr'
    rw [Real.dist_eq,abs_of_nonpos (sub_nonpos.mpr ht.2)]
    linarith [ht.1])
  rw [height_boundary hu.robin hs] at hh
  exact hz.not_gt hh

end CapillaryLp

