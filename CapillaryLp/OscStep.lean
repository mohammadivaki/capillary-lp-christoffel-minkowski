import CapillaryLp.DiffTest

/-! # Contraction of the oscillation of directional second derivatives -/
noncomputable section

open Set Metric Filter Topology TauCeti.PDE TauCeti.PDE.Capillary
open scoped NNReal RealInnerProductSpace ContDiff

namespace CapillaryLp.EK

variable {n N : ℕ} {R r S ρ h l L B M K J δ γ θ : ℝ} {α : ℝ≥0} {x y z a b : E n}
    {u : E n → ℝ} {A : E n → Mat n} {f g : Fin N → E n → ℝ}
variable {d : Directions n l L}

def Good (R : ℝ) (α : ℝ≥0) (f : Fin N → E n → ℝ) (B : ℝ) :=
  ∀ x S, 0 < S → S ≤ R → closedBall x S ⊆ disk n (2*R) →
    ∀ r, 0 < r → r ≤ S → osc f x r ≤ B * (r/S) ^ (α:ℝ)

def Directions.loss (d : Directions n l L) :=
  (d.θ + d.C * d.hi + 1) * (2 * d.N)

theorem Directions.loss_nonneg (d : Directions n l L) : 0 ≤ d.loss := by
  have := d.hθ
  have := d.hC
  have := d.hlo.trans_le d.hhi
  unfold loss
  positivity

theorem Planes.combo_approx (H : Planes R l L K M u A) (d : Directions n l L)
    (hK : 0 ≤ K) (hJ : 0 ≤ J) (hx : ball x r ⊆ disk n (2*R))
    (hf : ∀ i, ∀ y ∈ ball x r, |qq d u h i y - dd d u i y| ≤ J)
    (y : E n) (hy : y ∈ ball x r) :
    ∃ c : Fin d.N → ℝ, (∀ i, d.lo ≤ c i ∧ c i ≤ d.hi) ∧
      ∀ z ∈ ball x r, ∑ i, c i * (qq d u h i y - qq d u h i z) ≤
        K * (2*r) + d.N * (d.hi * (2*J)) := by
  obtain ⟨c,hc,he⟩ := H.combo d (hx hy)
  refine ⟨c,hc,fun z hz => ?_⟩
  have ht : dist y z ≤ 2*r := by
    linarith [dist_triangle_right y z x,mem_ball.mp hy,mem_ball.mp hz]
  calc
    _ ≤ ∑ i, (c i * (dd d u i y - dd d u i z) + d.hi * (2*J)) := by
      refine Finset.sum_le_sum fun i _ => ?_
      have hb : qq d u h i y - qq d u h i z ≤ dd d u i y - dd d u i z + 2*J := by
        linarith only [(abs_le.mp (hf i y hy)).2,(abs_le.mp (hf i z hz)).1]
      refine (mul_le_mul_of_nonneg_left hb (d.hlo.le.trans (hc i).1)).trans ?_
      rw [mul_add]
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_right (hc i).2 (by positivity))
    _ ≤ _ := by
      rw [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
      exact add_le_add ((he _ (hx hz)).trans (mul_le_mul_of_nonneg_left ht hK)) le_rfl

set_option maxHeartbeats 600000 in
theorem Planes.osc_step (H : Planes R l L K M u A) (hK : 0 ≤ K)
    (hB : 0 ≤ B) (hg : Good R α (dd d u) B)
    (hS : 0 < S) (hs : S ≤ R) (hx : closedBall x S ⊆ disk n (2*R))
    (hr : 0 < r) (hr' : 4*r ≤ S) (hh : 0 < h) (hh' : h ≤ r) :
    osc (dd d u) x (r/10) ≤ d.θ * osc (dd d u) x r +
      d.C * (K * (2*r)) + d.D * (2*K/h) * r^2 + d.loss * (B * (4*h/S) ^ (α:ℝ)) := by
  let J := B * (4*h/S) ^ (α:ℝ)
  have hJ : 0 ≤ J := by unfold J; positivity
  have hrS : r ≤ S := by linarith
  have he := in_disk hrS hx
  have ht (i : Fin d.N) (y : E n) (hy : y ∈ ball x r) :
      |qq d u h i y| ≤ M ∧ |qq d u h i y - dd d u i y| ≤ J := by
    have hc := ball_at hr' hx hy
    have hz : 2*h ≤ S/2 := by linarith
    obtain ⟨hp,hq⟩ := H.qq_pair d hh ((closedBall_subset_closedBall hz).trans hc) i
    refine ⟨hp,hq.trans ?_⟩
    rw [show J = B * (2*h/(S/2)) ^ (α:ℝ) by unfold J; congr 2; ring]
    exact hg _ _ (by positivity) (by linarith) hc _ (by positivity) hz
  have hf := fun i y hy => (ht i y hy).2
  have hb := fun i y hy => (ht i y hy).1
  have hm := H.dd_le d hrS hx
  have hc : UniformlyEllipticOn (ball x r) A l L :=
    ⟨H.ell.1,H.ell.2.1,fun _ hy => H.ell.2.2 (he hy)⟩
  have hhi := d.hlo.trans_le d.hhi
  have hq := d.step x r hr (qq d u h) A _ (2*K/h) M
    (show 0 ≤ K * (2*r) + d.N * (d.hi * (2*J)) by positivity) (by positivity)
    (fun i => (diff_cd H.reg _ _).contDiffOn) hc
    (fun y hy i => H.test_diff
      ((closedBall_subset_closedBall (by linarith : h ≤ S/2)).trans (ball_at hr' hx hy))
      hh (d.unit i)) hb (H.combo_approx d hK hJ he hf)
  have hsub : ball x (r/10) ⊆ ball x r := ball_subset_ball (by linarith)
  have hg₁ := osc_compare hr hm hf
  have hg₂ : osc (dd d u) x (r/10) ≤ osc (qq d u h) x (r/10) + d.N * (2*J) :=
    osc_compare (by positivity) (fun i y hy => hb i y (hsub hy)) fun i y hy => by
      rw [abs_sub_comm]
      exact hf i y (hsub hy)
  unfold Directions.loss
  change _ ≤ _ + _ * J
  linarith only [hg₂,hq,mul_le_mul_of_nonneg_left hg₁ d.hθ]

end CapillaryLp.EK

