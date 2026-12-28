import CapillaryLp.Directions

/-! # Second differences as subsolutions -/
noncomputable section

open Set Metric Filter Topology TauCeti.PDE TauCeti.PDE.Capillary
open scoped NNReal RealInnerProductSpace ContDiff

namespace CapillaryLp.EK

variable {n N : ℕ} {R r S ρ h l L B M K J δ γ θ : ℝ} {α : ℝ≥0} {x y z a b : E n}
    {u : E n → ℝ} {A : E n → Mat n} {f g : Fin N → E n → ℝ}
variable {d : Directions n l L}

theorem step_dist (x : E n) (ha : ‖a‖ = 1) (hh : 0 ≤ h) :
    dist x (x + h • a) = h := by
  rw [dist_comm,dist_eq_norm,add_sub_cancel_left,norm_smul,ha,Real.norm_of_nonneg hh,mul_one]

theorem ball_at (hr : 4*r ≤ S) (hx : closedBall x S ⊆ disk n (2*R))
    (hy : y ∈ ball x r) : closedBall y (S/2) ⊆ disk n (2*R) := by
  intro z hz
  apply hx
  rw [mem_closedBall] at hz ⊢
  rw [mem_ball] at hy
  linarith [dist_triangle z y x,dist_nonneg (x:=y) (y:=x)]

theorem in_disk (hr : r ≤ S) (hx : closedBall x S ⊆ disk n (2*R)) :
    ball x r ⊆ disk n (2*R) := ball_subset_closedBall.trans ((closedBall_subset_closedBall hr).trans hx)

theorem Planes.test_diff (H : Planes R l L K M u A)
    (hx : closedBall x h ⊆ disk n (2*R)) (hh : 0 < h) (ha : ‖a‖ = 1) :
    -(2*K/h) ≤ pairing (A x) (Hess (diff u a h) x) := by
  have ht (b : E n) (hb : ‖b‖ = 1) :
      pairing (A x) (Hess u x - Hess u (x+h • b)) ≤ K*h := by
    have hz : x + h • b ∈ closedBall x h :=
      mem_closedBall.mpr (by rw [dist_comm,step_dist x hb hh.le])
    simpa only [step_dist x hb hh.le] using
      H.test _ (hx (mem_closedBall_self hh.le)) _ (hx hz)
  have he : pairing (A x) (Hess (diff u a h) x) =
      -(pairing (A x) (Hess u x - Hess u (x+h • a)) +
        pairing (A x) (Hess u x - Hess u (x+h • (-a)))) / h^2 := by
    simp only [pairing,← Finset.sum_add_distrib,← Finset.sum_neg_distrib,Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    simp [Matrix.sub_apply,diff_D2 H.reg]
    ring
  rw [he,le_div_iff₀ (by positivity)]
  have he' : -(2*K/h)*h^2 = -(2*K*h) := by field_simp
  rw [he']
  linarith only [ht a ha,ht (-a) (by rwa [norm_neg])]

theorem Planes.dd_le (H : Planes R l L K M u A) (d : Directions n l L)
    (hr : r ≤ S) (hx : closedBall x S ⊆ disk n (2*R)) :
    ∀ i, ∀ y ∈ ball x r, |dd d u i y| ≤ M := fun i _ hy =>
  H.bound _ (in_disk hr hx hy) _ (d.unit i)

theorem Planes.qq_pair (H : Planes R l L K M u A) (d : Directions n l L)
    (hh : 0 < h) (hx : closedBall x (2*h) ⊆ disk n (2*R)) (i : Fin d.N) :
    |qq d u h i x| ≤ M ∧ |qq d u h i x - dd d u i x| ≤ osc (dd d u) x (2*h) := by
  obtain ⟨t,ht,he⟩ := diff_mean H.reg x (d.ξ i) hh
  have hb (a : E n) (ha : ‖a‖ = 1) : x + t • a ∈ ball x (2*h) :=
    mem_ball.mpr (by rw [dist_comm,step_dist x ha ht.1.le]; linarith [ht.2])
  have ha := hb _ (d.unit i)
  have hc := hb (-(d.ξ i)) (by rw [norm_neg,d.unit])
  have hf := H.dd_le d le_rfl hx
  have hz : x ∈ ball x (2*h) := mem_ball_self (by positivity)
  change 2 * qq d u h i x = dd d u i _ + dd d u i _ at he
  constructor
  · rw [abs_le]
    constructor <;> linarith only [he,(abs_le.mp (hf i _ ha)).1,(abs_le.mp (hf i _ ha)).2,
      (abs_le.mp (hf i _ hc)).1,(abs_le.mp (hf i _ hc)).2]
  · have h₁ := abs_le.mp (osc_pair hf ha hz i)
    have h₂ := abs_le.mp (osc_pair hf hc hz i)
    rw [abs_le]
    constructor <;> linarith only [he,h₁.1,h₁.2,h₂.1,h₂.2]

end CapillaryLp.EK

