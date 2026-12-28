import CapillaryLp.RankViscosity

/-! # The translated test function -/
noncomputable section

open Set Metric Filter Topology
open scoped RealInnerProductSpace ContDiff

namespace CapillaryLp

variable {n : ℕ} {R : ℝ} {u v : E n → ℝ} {x y : E n}

open Matrix
open scoped Matrix.Norms.Elementwise

variable {c a b : E n} {r A C : ℝ} {k : ℕ} {d : ℝ} {f ψ : E n → ℝ}

def offset (t m : ℝ) (u : E n → ℝ) := t • u + (fun _ => m)

theorem offset_cd (hu : ContDiffAt ℝ 2 u x) (t m : ℝ) :
    ContDiffAt ℝ 2 (offset t m u) x :=
  (contDiffAt_const.smul hu).add contDiffAt_const

theorem offset_grad (hu : DifferentiableAt ℝ u x) (t m : ℝ) :
    gradient (offset t m u) x = t • gradient u x := by
  apply ext_inner_right ℝ
  intro b
  rw [inner_gradient_left,real_inner_smul_left,inner_gradient_left,
    show fderiv ℝ (offset t m u) x = _ from ((hu.hasFDerivAt.const_smul t).add_const m).fderiv]
  rfl

theorem Hess_const (m : ℝ) (x : E n) : Hess (fun _ => m) x = 0 := by
  ext i j
  simp

theorem offset_Hess (hu : ContDiffAt ℝ 2 u x) (t m : ℝ) :
    Hess (offset t m u) x = t • Hess u x := by
  rw [offset,Hess_add (show ContDiffAt ℝ 2 (t • u) x from contDiffAt_const.smul hu)
    contDiffAt_const,Hess_const,add_zero,Hess_smul hu]

theorem StrictBarrier.no_test {t m : ℝ} (hb : StrictBarrier k u C A r c)
    (hC : 0 ≤ C) (ht : 0 < t) (hm : m ≤ 0) (hx : ‖x‖ < R)
    (h1 : r/2 ≤ ‖x-c‖) (h2 : ‖x-c‖ ≤ r)
    (h : ViscosityInequality R k u C)
    (hd : offset t m (barrier A r c) x = leastRadius u x ∧
      ∀ᶠ y in 𝓝 x, offset t m (barrier A r c) y ≤ leastRadius u y) : False := by
  have hc := barrier_cd A r c x
  have he : offset t m (barrier A r c) x + ‖gradient (offset t m (barrier A r c)) x‖ ≤
      t * (barrier A r c x + ‖gradient (barrier A r c) x‖) := by
    rw [offset_grad (cd2_diff hc),norm_smul,Real.norm_of_nonneg ht.le]
    change t * barrier A r c x + m + _ ≤ _
    linarith only [hm]
  have hl := (h x hx _ (offset_cd hc _ _) hd.1 hd.2).trans (mul_le_mul_of_nonneg_left he hC)
  rw [offset_Hess hc,map_smul,smul_eq_mul] at hl
  linarith only [hl,mul_lt_mul_of_pos_left (hb _ h1 h2) ht]


end CapillaryLp

