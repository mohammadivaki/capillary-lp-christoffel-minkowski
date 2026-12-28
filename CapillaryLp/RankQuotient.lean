import CapillaryLp.BarrierChoice

/-! # The least radius on a compact subset of the strictly convex region -/
noncomputable section

open Set Metric Filter Topology
open scoped RealInnerProductSpace ContDiff

namespace CapillaryLp

variable {n : ℕ} {R : ℝ} {u v : E n → ℝ} {x y : E n}

open Matrix
open scoped Matrix.Norms.Elementwise

variable {c a b : E n} {r A C : ℝ} {k : ℕ} {d : ℝ} {f ψ : E n → ℝ}

def PosAt (u : E n → ℝ) (x : E n) := ∀ a : E n, a ≠ 0 → 0 < D2 u x a a

theorem posAt_of_pd (hc : ContDiffAt ℝ 2 u x) (hh : (Hess u x).PosDef) :
    PosAt u x := by
  intro a ha
  rw [← Hess_pair hc]
  simpa only [star_trivial] using hh.dotProduct_mulVec_pos (show a.ofLp ≠ 0 by simpa)

theorem shift_norm (x c : E n) : ‖x‖ ≤ ‖c‖ + ‖x-c‖ := by
  simpa using norm_add_le c (x-c)

theorem ball_subset_disk (h : ‖c‖ + r ≤ R) : closedBall c r ⊆ disk n R := by
  intro x hx
  have he : ‖x-c‖ ≤ r := by simpa [mem_closedBall,dist_eq_norm] using hx
  exact mem_disk.mpr ((shift_norm x c).trans ((add_le_add_right he _).trans h))

def radiusQuotient (u : E n → ℝ) (p : E n × E n) :=
  D2 u p.1 p.2 p.2 / D2 w p.1 p.2 p.2

theorem unit_ne (ha : ‖a‖ = 1) : a ≠ 0 := norm_pos_iff.mp (by rw [ha]; norm_num)

theorem C2.quotient_cont (hu : C2 R u) {S : Set (E n)} (hs : S ⊆ disk n R) :
    ContinuousOn (radiusQuotient u) (S ×ˢ sphere (0:E n) 1) :=
  (hu.contPair.div (w_reg n R).contPair (fun _ hp =>
    (D2_w_pos _ (unit_ne (mem_sphere_zero_iff_norm.mp hp.2))).ne')).mono
      (Set.prod_mono hs (Subset.refl _))

theorem PosAt.quotient_pos (h : PosAt u x) (ha : ‖a‖ = 1) : 0 < radiusQuotient u (x,a) :=
  div_pos (h _ (unit_ne ha)) (D2_w_pos _ (unit_ne ha))

theorem compact_posAt (hu : C2 R u) {S : Set (E n)} (hc : IsCompact S)
    (hs : S ⊆ disk n R) (hp : ∀ x ∈ S, PosAt u x) :
    ∃ B : ℝ, 0 < B ∧ ∀ x ∈ S, ∀ a : E n, ‖a‖ = 1 → B ≤ radiusQuotient u (x,a) := by
  obtain ⟨B,hB,hb⟩ := compact_positive (hc.prod (isCompact_sphere _ _))
    (hu.quotient_cont hs) (fun p h => (hp _ h.1).quotient_pos (mem_sphere_zero_iff_norm.mp h.2))
  exact ⟨B,hB,fun _ hx _ ha => hb _ ⟨hx,mem_sphere_zero_iff_norm.mpr ha⟩⟩

theorem barrier_le_one (hA : 0 < A) (r : ℝ) (c x : E n) : barrier A r c x ≤ 1 := by
  refine (sub_le_self _ (Real.exp_pos _).le).trans (Real.exp_le_one_iff.mpr ?_)
  rw [quad,real_inner_self_eq_norm_sq]
  exact mul_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)

theorem barrier_factor (hu : C2 R u) (hA : 0 < A) (hr : 0 < r) (hs : ‖c‖ + r ≤ R)
    (hp : ∀ x : E n, ‖x-c‖ < r → PosAt u x) :
    ∃ t : ℝ, 0 < t ∧
      (∀ x : E n, ‖x-c‖ ≤ r/2 → ∀ a : E n, ‖a‖ = 1 →
        t * barrier A r c x ≤ radiusQuotient u (x,a)) ∧
      ∀ x ∈ closedBall c r, t * (barrier A r c x + ‖gradient (barrier A r c) x‖) ≤ 1 := by
  have hm : closedBall c (r/2) ⊆ disk n R := ball_subset_disk (by linarith)
  obtain ⟨B,hB,hb⟩ := compact_posAt hu (isCompact_closedBall _ _) hm (by
    intro x hx
    apply hp
    rw [mem_closedBall,dist_eq_norm] at hx
    linarith)
  have hc : ContinuousOn (fun x => barrier A r c x + ‖gradient (barrier A r c) x‖)
      (closedBall c r) := fun y _ =>
    ((barrier_cd A r c y).continuousAt.add (grad_reg (barrier_cd A r c y)).continuousAt.norm).continuousWithinAt
  obtain ⟨D,hD⟩ := (isCompact_closedBall _ _).bddAbove_image hc
  let t := min B (|D|+1)⁻¹
  have ht : 0 < t := by unfold t; positivity
  refine ⟨t,ht,?_,?_⟩
  · intro x hx a ha
    have hl := hb x (by rwa [mem_closedBall,dist_eq_norm]) a ha
    exact (mul_le_of_le_one_right ht.le (barrier_le_one hA r c x)).trans
      ((min_le_left _ _).trans hl)
  · intro x hx
    have hd : barrier A r c x + ‖gradient (barrier A r c) x‖ ≤ D := hD ⟨x,hx,rfl⟩
    have hh : 0 < |D| + 1 := by positivity
    calc
      _ ≤ t * (|D|+1) := mul_le_mul_of_nonneg_left (by linarith [le_abs_self D]) ht.le
      _ ≤ (|D|+1)⁻¹ * (|D|+1) := mul_le_mul_of_nonneg_right (min_le_right _ _) hh.le
      _ = 1 := inv_mul_cancel₀ hh.ne'


end CapillaryLp

