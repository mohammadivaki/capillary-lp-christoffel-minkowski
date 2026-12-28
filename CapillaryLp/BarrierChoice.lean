import CapillaryLp.Barrier

/-! # The strict differential inequality on the outer annulus -/
noncomputable section

open Set Metric Filter Topology
open scoped RealInnerProductSpace ContDiff

namespace CapillaryLp

variable {n : ℕ} {R : ℝ} {u v : E n → ℝ} {x y : E n}

open Matrix
open scoped Matrix.Norms.Elementwise

variable {c a b : E n} {r A C : ℝ} {k : ℕ} {d : ℝ} {f ψ : E n → ℝ}

theorem compact_positive {X : Type*} [TopologicalSpace X] {S : Set X} {g : X → ℝ}
    (hs : IsCompact S) (hg : ContinuousOn g S) (hp : ∀ x ∈ S, 0 < g x) :
    ∃ B : ℝ, 0 < B ∧ ∀ x ∈ S, B ≤ g x := by
  rcases S.eq_empty_or_nonempty with h|h
  · exact ⟨1,one_pos,by simp [h]⟩
  obtain ⟨x,hx,he⟩ := hs.exists_isMinOn h hg
  exact ⟨g x,hp x hx,fun _ hy => he hy⟩

theorem RankEquation.lin_cont (h : RankEquation R k d f u) (hx : x ∈ disk n R) :
    ContinuousAt (fun y => lin k y (Hess u y)) x :=
  cont_lin continuousAt_id (cd4_Hess (h.reg _ hx)).continuousAt (h.level _ hx)

theorem barrier_parameter {B b : ℝ} (hb : 0 < b) (hC : 0 ≤ C) (r : ℝ) :
    ∃ A : ℝ, 0 < A ∧ C * (1+A*r) < A^2*b - A*B := by
  obtain ⟨A,hA⟩ := exists_gt (max (1:ℝ) ((B+C*(1+r))/b))
  have ha : (0:ℝ) < 1 := one_pos
  have hl := (le_max_left _ _).trans_lt hA
  have hh := (div_lt_iff₀ hb).mp ((le_max_right _ _).trans_lt hA)
  refine ⟨A,ha.trans hl,?_⟩
  nlinarith only [mul_lt_mul_of_pos_left hh (ha.trans hl),mul_le_mul_of_nonneg_left hl.le hC]

def StrictBarrier (k : ℕ) (u : E n → ℝ) (C A r : ℝ) (c : E n) :=
  ∀ x : E n, r/2 ≤ ‖x-c‖ → ‖x-c‖ ≤ r →
    C * (barrier A r c x + ‖gradient (barrier A r c) x‖) <
      lin k x (Hess u x) (Hess (barrier A r c) x)

theorem RankEquation.barrier_exists (h : RankEquation R k d f u) (hC : 0 ≤ C)
    (hr : 0 < r) (hs : closedBall c r ⊆ disk n R) :
    ∃ A : ℝ, 0 < A ∧ StrictBarrier k u C A r c := by
  let S := closedBall c r ∩ {y | r/2 ≤ ‖y-c‖}
  have hS : IsCompact S := (isCompact_closedBall c r).inter_right
    (isClosed_le continuous_const (continuous_id.sub continuous_const).norm)
  have hl : ContinuousOn (fun y => lin k y (Hess u y)) S :=
    fun _ hy => (h.lin_cont (hs hy.1)).continuousWithinAt
  have ho : ContinuousOn (fun y => lin k y (Hess u y) (outer (y-c) (y-c))) S := by
    intro y hy
    have hc : ContinuousAt (fun y => y-c) y := continuousAt_id.sub continuousAt_const
    exact ((h.lin_cont (hs hy.1)).clm_apply (cont_outer hc hc)).continuousWithinAt
  obtain ⟨b,hb,hb'⟩ := compact_positive hS ho (fun y hy =>
    h.elliptic (hs hy.1) (norm_pos_iff.mp ((half_pos hr).trans_le hy.2)))
  obtain ⟨B,hB⟩ := hS.bddAbove_image (hl.clm_apply (continuousOn_const (c := (1:Mat n))))
  obtain ⟨A,hA,he⟩ := barrier_parameter hb hC r
  refine ⟨A,hA,?_⟩
  intro x hx hx'
  have hm : x ∈ S := ⟨mem_closedBall.mpr (by rwa [dist_eq_norm]),hx⟩
  have hlower := hb' _ hm
  have hupper : lin k x (Hess u x) 1 ≤ B := hB ⟨x,hm,rfl⟩
  have hg := gaussian_pos A c x
  rw [norm_gradient_barrier hA,Hess_barrier,map_smul,map_sub,map_smul,map_smul,
    smul_eq_mul,smul_eq_mul,smul_eq_mul]
  calc
    _ ≤ gaussian A c x * (C * (1+A*r)) := by
      unfold barrier
      have hh := (mul_le_mul_of_nonneg_left hx' (mul_pos hA hg).le)
      have hd := Real.exp_pos (-A * (r^2/2))
      linarith only [mul_le_mul_of_nonneg_left hh hC,mul_nonneg hC hd.le]
    _ < gaussian A c x * (A^2*b - A*B) := mul_lt_mul_of_pos_left he hg
    _ ≤ _ := mul_le_mul_of_nonneg_left (sub_le_sub
      (mul_le_mul_of_nonneg_left hlower (sq_nonneg _))
      (mul_le_mul_of_nonneg_left hupper hA.le)) hg.le


end CapillaryLp

