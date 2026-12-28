import CapillaryLp.OscStep

/-! # Choice of the Hölder exponent and the difference scale -/
noncomputable section

open Set Metric Filter Topology TauCeti.PDE TauCeti.PDE.Capillary
open scoped NNReal RealInnerProductSpace ContDiff

namespace CapillaryLp.EK

variable {n N : ℕ} {R r S ρ h l L B M K J δ γ θ : ℝ} {α : ℝ≥0} {x y z a b : E n}
    {u : E n → ℝ} {A : E n → Mat n} {f g : Fin N → E n → ℝ}
variable {d : Directions n l L}

def Directions.ratio (d : Directions n l L) (α : ℝ≥0) (δ : ℝ) :=
  d.θ * (10:ℝ)^(α:ℝ) + d.loss * (40*δ)^(α:ℝ)

theorem Directions.choose (d : Directions n l L) :
    ∃ (α : ℝ≥0) (δ : ℝ), 0 < α ∧ α < 1 ∧ 0 < δ ∧ δ < 1 ∧
      0 ≤ d.ratio α δ ∧ d.ratio α δ < 1 := by
  have hp : ∀ᶠ t : ℝ in 𝓝[>] (0:ℝ), 0 < t ∧ t < 1 :=
    (show ∀ᶠ t : ℝ in 𝓝[>] (0:ℝ), 0 < t from self_mem_nhdsWithin).and
      ((gt_mem_nhds (show (0:ℝ) < 1 by norm_num) : Iio (1:ℝ) ∈ 𝓝 (0:ℝ)) |>
        mem_nhdsWithin_of_mem_nhds)
  have hc : ContinuousAt (fun t : ℝ => d.θ * (10:ℝ)^t) 0 := by fun_prop
  have ht := hc.eventually (gt_mem_nhds (show d.θ * (10:ℝ)^(0:ℝ) < 1 by simpa using d.lt))
  obtain ⟨a,⟨ha,hb⟩,he⟩ := (hp.and (ht.filter_mono nhdsWithin_le_nhds)).exists
  change d.θ * (10:ℝ)^a < 1 at he
  let α : ℝ≥0 := ⟨a,ha.le⟩
  have hf : ContinuousAt (fun t : ℝ => d.ratio α t) 0 := by
    unfold ratio
    change ContinuousAt (fun t : ℝ => d.θ * (10:ℝ)^a + d.loss * (40*t)^a) 0
    fun_prop (disch := positivity)
  have hg : d.ratio α 0 < 1 := by
    change d.θ * (10:ℝ)^a + d.loss * (40*(0:ℝ))^a < 1
    simp [Real.zero_rpow ha.ne',he]
  obtain ⟨δ,⟨hδ,hδ'⟩,hj⟩ := (hp.and
    ((hf.eventually (gt_mem_nhds hg)).filter_mono nhdsWithin_le_nhds)).exists
  refine ⟨α,δ,ha,hb,hδ,hδ',?_,hj⟩
  have := d.hθ
  have := d.loss_nonneg
  unfold ratio
  positivity

def Directions.cost (d : Directions n l L) (K δ : ℝ) :=
  20*d.C*K + 20*d.D*K/δ

theorem Directions.cost_nn (d : Directions n l L) (hK : 0 ≤ K) (hδ : 0 < δ) :
    0 ≤ d.cost K δ := by
  have := d.hC
  have := d.hD
  unfold cost
  positivity

def Directions.base (d : Directions n l L) (α : ℝ≥0) (R K M δ : ℝ) :=
  max (d.cost K δ * R) (d.N * (2*M) * (40:ℝ) ^ (α:ℝ))

theorem radius_error (hr : 0 < r) (hr' : r ≤ S) (hs : S ≤ R)
    (hα : α ≤ 1) : r ≤ R * (r/S) ^ (α:ℝ) := by
  have hS := hr.trans_le hr'
  have ha := Real.rpow_le_rpow_of_exponent_ge (by positivity : 0 < r/S)
    ((div_le_one hS).mpr hr') (show (α:ℝ) ≤ 1 by exact_mod_cast hα)
  rw [Real.rpow_one] at ha
  exact (show r = S * (r/S) by field_simp).le.trans (mul_le_mul hs ha (by positivity) (hS.le.trans hs))

theorem big_scale (hr : 0 < r) (hS : 0 < S) (hr' : S ≤ 40*r)
    (hM : 0 ≤ M) : M ≤ M * (40:ℝ) ^ (α:ℝ) * (r/S) ^ (α:ℝ) := by
  rw [mul_assoc,← Real.mul_rpow (by norm_num) (by positivity)]
  exact le_mul_of_one_le_right hM (Real.one_le_rpow (by
    rw [← mul_div_assoc,le_div_iff₀ hS,one_mul]; exact hr') α.coe_nonneg)

set_option maxHeartbeats 600000 in
theorem Planes.small_step (H : Planes R l L K M u A) (hK : 0 ≤ K)
    (hB : 0 ≤ B) (hg : Good R α (dd d u) B) (hα : α ≤ 1) (hδ : 0 < δ) (hd : δ ≤ 1)
    (hS : 0 < S) (hs : S ≤ R) (hx : closedBall x S ⊆ disk n (2*R))
    (hr : 0 < r) (hr' : 40*r ≤ S) :
    osc (dd d u) x r ≤ (d.ratio α δ * B + d.cost K δ * R) * (r/S) ^ (α:ℝ) := by
  have hu := H.osc_step hK hB hg hS hs hx (show 0 < 10*r by positivity) (by linarith)
    (show 0 < δ * (10*r) by positivity) (mul_le_of_le_one_left (by positivity) hd)
  rw [show 10*r/10 = r by ring, show 4*(δ*(10*r))/S = 40*δ*(r/S) by ring,
    Real.mul_rpow (by positivity) (by positivity)] at hu
  have he := hg _ _ hS hs hx (10*r) (by positivity) (by linarith)
  rw [show 10*r/S = 10*(r/S) by ring,Real.mul_rpow (by norm_num) (by positivity)] at he
  have hq : d.C * (K * (2*(10*r))) + d.D * (2*K/(δ*(10*r))) * (10*r)^2 =
      d.cost K δ * r := by
    unfold Directions.cost
    field_simp
    ring
  have hz := mul_le_mul_of_nonneg_left (radius_error hr (by linarith) hs hα) (d.cost_nn hK hδ)
  unfold Directions.ratio
  linarith only [hu,hq,hz,mul_le_mul_of_nonneg_left he d.hθ]

end CapillaryLp.EK

