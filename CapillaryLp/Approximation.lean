import CapillaryLp.Cutoff
import CapillaryLp.Concentration
import CapillaryLp.PolynomialSolution

/-! # Even polynomial approximations with a common Hölder bound -/
noncomputable section

open Set Metric Filter Topology
open scoped RealInnerProductSpace ContDiff

namespace CapillaryLp

variable {n : ℕ} {R : ℝ} {u v : E n → ℝ} {x y : E n}

namespace PolynomialData

variable {m d j : ℕ} {a b : E n}

open MeasureTheory
open scoped NNReal

variable {g f : E n → ℝ} {S T : ℝ} {α K : ℝ≥0}

theorem average_bound {B : ℝ} (hb : ∀ y, |f y| ≤ B) (hT : 0 < T)
    (j : ℕ) (x : E n) : |average T j f x| ≤ B := by
  have hn := normalizer_pos n hT j
  rw [average,abs_div,abs_of_pos hn,div_le_iff₀ hn,mul_comm B,← add_zero (_ * _),
    ← mul_zero (ballVol n T)]
  refine kernel_estimate j ?_
  intro z hz
  rw [abs_mul,abs_of_nonneg (kernel_nonneg hz _),add_zero]
  exact mul_le_mul_of_nonneg_left (hb _) (kernel_nonneg hz _)

def symmetrize (u : E n → ℝ) := (1/2:ℝ) • (u + reflect u)

theorem symmetrize_apply (u : E n → ℝ) (x : E n) :
    symmetrize u x = (1/2:ℝ) * (u x + u (-x)) := rfl

theorem symmetrize_holder (h : HolderWith K α u) :
    HolderWith K α (symmetrize u) := by
  refine holderOnWith_univ.mp (HolderOnWith.of_dist_le (fun x _ y _ => ?_))
  have h1 := h.dist_le x y
  have h2 := h.dist_le (-x) (-y)
  rw [dist_neg_neg] at h2
  rw [Real.dist_eq] at h1 h2
  rw [Real.dist_eq,symmetrize_apply,symmetrize_apply,abs_le]
  constructor <;> linarith only [(abs_le.mp h1).1,(abs_le.mp h1).2,(abs_le.mp h2).1,(abs_le.mp h2).2]

theorem symmetrize_bound {B : ℝ} (hb : ∀ y, |u y| ≤ B) (x : E n) :
    |symmetrize u x| ≤ B := by
  rw [symmetrize_apply,abs_le]
  constructor <;> linarith only [(abs_le.mp (hb x)).1,(abs_le.mp (hb x)).2,
    (abs_le.mp (hb (-x))).1,(abs_le.mp (hb (-x))).2]

theorem polynomial_approximation (hR : 0 < R) (hα : 0 < α) (ha : α ≤ 1)
    (hf : HolderOnWith K α f (disk n R)) (he : EvenOn R f) :
    ∃ B : ℝ≥0, ∃ p : ℕ → E n → ℝ, (∀ j, p j ∈ evenPoly n (2*j)) ∧
      (∀ j, HolderOnWith B α (p j) (disk n R)) ∧
      (∀ j, ∀ x ∈ disk n R, |p j x| ≤ B) ∧
      ∀ x ∈ disk n R, Tendsto (fun j => p j x) atTop (𝓝 (f x)) := by
  obtain ⟨B,hB,hb⟩ := extend_holder hR hα ha hf
  let g := extend R f
  let T := 2*R+1
  have hT : 0 < T := by unfold T; positivity
  have hc : Continuous g := hB.continuous hα
  let p (j : ℕ) := (normalizer n T j)⁻¹ • moment T j g
  let q (j : ℕ) := average T j g
  have heq (j : ℕ) (x : E n) (hx : x ∈ disk n R) : p j x = q j x := by
    have hz (y : E n) (hy : T-R ≤ ‖y‖) : g y = 0 :=
      extend_zero f (by unfold T at hy; linarith)
    change (normalizer n T j)⁻¹ * moment T j g x = average T j g x
    rw [average_moment hx hz j,div_eq_inv_mul]
  have hs (j : ℕ) : EqOn (symmetrize (p j)) (symmetrize (q j)) (disk n R) := by
    intro x hx
    rw [symmetrize_apply,symmetrize_apply,heq _ _ hx,heq _ _ (by simpa using hx : -x ∈ disk n R)]
  refine ⟨B,fun j => symmetrize (p j),?_,?_,?_,?_⟩
  · intro j
    exact Submodule.smul_mem _ _ (poly_even_part
      (Submodule.smul_mem _ _ (moment_poly hc.continuousOn j)))
  · intro j
    refine HolderOnWith.of_dist_le fun x hx y hy => ?_
    dsimp only
    rw [hs _ hx,hs _ hy]
    exact (symmetrize_holder (average_holder hT hα hB j)).dist_le _ _
  · intro j x hx
    dsimp only
    rw [hs _ hx]
    exact symmetrize_bound (average_bound hb hT j) x
  · intro x hx
    have h1 := average_tendsto hc hb hT x
    have h2 := average_tendsto hc hb hT (-x)
    have h := (h1.add h2).const_mul (1/2:ℝ)
    have hy : -x ∈ disk n R := by simpa using hx
    rw [show g x = f x from extend_eq hR f hx,show g (-x) = f (-x) from extend_eq hR f hy,
      he x hx,show 1/2 * (f x + f x) = f x by ring] at h
    exact h.congr (fun j => (hs j hx).symm)

end PolynomialData


end CapillaryLp

