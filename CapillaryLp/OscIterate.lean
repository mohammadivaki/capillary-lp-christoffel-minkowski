import CapillaryLp.OscScale

/-! # A bound independent of the initial seminorm -/
noncomputable section

open Set Metric Filter Topology TauCeti.PDE TauCeti.PDE.Capillary
open scoped NNReal RealInnerProductSpace ContDiff

namespace CapillaryLp.EK

variable {n N : ℕ} {R r S ρ h l L B M K J δ γ θ : ℝ} {α : ℝ≥0} {x y z a b : E n}
    {u : E n → ℝ} {A : E n → Mat n} {f g : Fin N → E n → ℝ}
variable {d : Directions n l L}

theorem Good.mono (hg : Good R α f B) (h : B ≤ J) : Good R α f J := by
  intro x S hS hs hx r hr hr'
  exact (hg x S hS hs hx r hr hr').trans (mul_le_mul_of_nonneg_right h (by positivity))

theorem improve (hγ : 0 ≤ γ) (hγ' : γ < 1) (hJ : 0 ≤ J)
    (step : ∀ B, 0 ≤ B → Good R α f B → Good R α f (γ * B + J))
    (hf : ∃ B, 0 ≤ B ∧ Good R α f B) : Good R α f (1 + J / (1-γ)) := by
  obtain ⟨B,hB,hg⟩ := hf
  have hc : 0 < 1-γ := by linarith
  have hw : 0 ≤ J/(1-γ) := by positivity
  have he (m : ℕ) : Good R α f (γ^m * B + J/(1-γ)) := by
    induction m with
    | zero => exact hg.mono (by simpa)
    | succ m ih =>
      refine (step _ (by positivity) ih).mono ?_
      rw [pow_succ]
      apply le_of_eq
      field_simp
      ring
  have hl := (tendsto_pow_atTop_nhds_zero_of_lt_one hγ hγ').mul_const B
  obtain ⟨m,hm⟩ := (hl.eventually (gt_mem_nhds (show (0:ℝ)*B < 1 by simp))).exists
  exact (he m).mono (add_le_add (show γ^m*B < 1 from hm).le le_rfl)

theorem Planes.good (H : Planes R l L K M u A) (hK : 0 ≤ K) (hM : 0 ≤ M)
    (hB : 0 ≤ B) (hg : Good R α (dd d u) B) (hα : α ≤ 1) (hδ : 0 < δ) (hd : δ ≤ 1)
    (hp : 0 ≤ d.ratio α δ) :
    Good R α (dd d u) (d.ratio α δ * B + d.base α R K M δ) := by
  intro x S hS hs hx r hr hr'
  rcases le_total (40*r) S with ht|ht
  · exact (H.small_step hK hB hg hα hδ hd hS hs hx hr ht).trans
      (mul_le_mul_of_nonneg_right (add_le_add le_rfl (le_max_left _ _)) (by positivity))
  · exact (osc_sup hr (H.dd_le d hr' hx)).trans ((big_scale (α:=α) hr hS ht (by positivity)).trans
      (mul_le_mul_of_nonneg_right ((le_max_right _ _).trans
        (le_add_of_nonneg_left (mul_nonneg hp hB))) (by positivity)))

theorem uniform_osc (d : Directions n l L) (hR : 0 < R) (hK : 0 ≤ K) (hM : 0 ≤ M) :
    ∃ (α : ℝ≥0) (B : ℝ), 0 < α ∧ α < 1 ∧ 0 ≤ B ∧
      ∀ u A, Planes R l L K M u A →
      (∃ J, 0 ≤ J ∧ Good R α (dd d u) J) → Good R α (dd d u) B := by
  obtain ⟨α,δ,hα,ha,hδ,hd,hp,hq⟩ := d.choose
  have hj : 0 ≤ d.base α R K M δ :=
    (mul_nonneg (d.cost_nn hK hδ) hR.le).trans (le_max_left _ _)
  have hc := sub_pos.mpr hq
  refine ⟨α,1 + d.base α R K M δ / (1 - d.ratio α δ),hα,ha,by positivity,?_⟩
  intro u A H hf
  exact improve hp hq hj (fun _ hb hg => H.good hK hM hb hg ha.le hδ hd.le hp) hf

end CapillaryLp.EK

