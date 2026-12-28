import CapillaryLp.LLNComparison
import CapillaryLp.LLNSecondMaximum

/-! # Continuation of oblique operators through elliptic coefficients -/
noncomputable section

open Set Metric Filter Topology TauCeti
open scoped NNReal RealInnerProductSpace ContDiff

namespace CapillaryLp.DiskSpace

variable {ι : Type} {n : ℕ} {R : ℝ} {α : ℝ≥0} {x y : E n}
    {X Y Z : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {f f' : E n → X} {g : E n → Y} {D : E n → E n →L[ℝ] X} {m j : ℕ}
    {u v : E n → ℝ} {a b : E n}

open HolderModel
open scoped Matrix.Norms.Elementwise

namespace LLN

variable {B : HolderModel n R α m ℝ} {M : HolderModel n R α 4 ℝ}
    {N : HolderModel n R α 2 ℝ} {H : HolderModel n R α 3 ℝ}
    {G : HolderModel n R α 0 ℝ} {L : HolderModel n R α 1 ℝ}
    {d t : ℝ} {A : E n → DualMat n} {β : E n → E n}

open CapillaryLp.LLN

variable {l l' b b' : ℝ} {A' : E n → DualMat n}
    {B₀ B₁ : M.Even →L[ℝ] Input N H}

def blend (A A' : E n → DualMat n) (t : ℝ) (x : E n) :=
  (1-t) • A x + t • A' x

theorem blend_elliptic (h : EllipticBounds l b (A x)) (h' : EllipticBounds l' b' (A' x))
    (ht : t ∈ Icc (0:ℝ) 1) :
    EllipticBounds (min l l') (max b b') (blend A A' t x) := by
  have ha := sub_nonneg.mpr ht.2
  constructor
  · intro v
    have hu := h.1 v
    have hv := h'.1 v
    rw [principal_form] at hu hv
    rw [principal_form]
    change min l l' * ‖v‖^2 ≤ (1-t) * A x (CapillaryLp.outer v v) + t * A' x (CapillaryLp.outer v v)
    have h₀ := (mul_le_mul_of_nonneg_right (min_le_left l l') (sq_nonneg ‖v‖)).trans hu
    have h₁ := (mul_le_mul_of_nonneg_right (min_le_right l l') (sq_nonneg ‖v‖)).trans hv
    exact (show min l l' * ‖v‖^2 = (1-t) * (min l l' * ‖v‖^2) + t * (min l l' * ‖v‖^2) by ring).le.trans
      (add_le_add (mul_le_mul_of_nonneg_left h₀ ha) (mul_le_mul_of_nonneg_left h₁ ht.1))
  intro v w
  have hu := h.2 v w
  have hv := h'.2 v w
  rw [principal_form] at hu hv
  rw [principal_form]
  change |(1-t) * A x (CapillaryLp.outer w v) + t * A' x (CapillaryLp.outer w v)| ≤ _
  let K := max b b' * ‖w‖ * ‖v‖
  have h₀ : |A x (CapillaryLp.outer w v)| ≤ K := hu.trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _)
      (norm_nonneg _)) (norm_nonneg _))
  have h₁ : |A' x (CapillaryLp.outer w v)| ≤ K := hv.trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right _ _)
      (norm_nonneg _)) (norm_nonneg _))
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_mul,abs_of_nonneg ha,abs_of_nonneg ht.1]
  exact (add_le_add (mul_le_mul_of_nonneg_left h₀ ha) (mul_le_mul_of_nonneg_left h₁ ht.1)).trans
    (show (1-t)*K + t*K ≤ K by linarith)

theorem blend_regular (hr : RangeCondition R α) (h : Regular R α 2 A)
    (h' : Regular R α 2 A') (t : ℝ) : Regular R α 2 (blend A A' t) := by
  have hh (c : ℝ) : Regular R α 2 (fun _ : E n => c) :=
    regular_smooth hr.high.le (fun _ _ => contDiffAt_const) _
  exact ((hh (1-t)).smul h hr.low).add ((hh t).smul h' hr.low)

theorem IsSecond.blend (h : IsSecond A d 1 B₀) (h' : IsSecond A' d 1 B₁) (t : ℝ) :
    IsSecond (blend A A' t) d 1 ((1-t) • B₀ + t • B₁) := by
  constructor
  · intro s u hu he x hx
    change N.function ((1-t) • (B₀ s).1 + t • (B₁ s).1) x = _
    rw [← N.atPoint_apply ⟨x,hx⟩,map_add,map_smul,map_smul,N.atPoint_apply,N.atPoint_apply,
      h.first _ _ hu he hx,h'.first _ _ hu he hx]
    rfl
  intro s u hu he x
  change H.boundaryAt x ((1-t) • (B₀ s).2 + t • (B₁ s).2) = _
  rw [map_add,map_smul,map_smul,h.second _ _ hu he,h'.second _ _ hu he,smul_eq_mul,smul_eq_mul]
  ring

theorem boundary_lift_bound {z : ι → H.Boundary} (hr : RangeCondition R α)
    (hz : ∀ i, ‖z i‖ ≤ 1) :
    ∃ V : ι → E n → ℝ, UniformRegular R α 3 V ∧
      ∀ i, ∀ x : Rim n R, H.boundaryAt x (z i) = V i x := by
  choose v hv hb using fun i => Submodule.Quotient.norm_mk_lt (z i) zero_lt_one
  have hh (i : ι) : ‖v i‖ ≤ 2 := (hb i).le.trans (by linarith [hz i])
  refine ⟨_,UniformRegular.even_bound H hr hh,fun i x => ?_⟩
  rw [← hv i]
  exact H.atRim_apply x _

end LLN

end CapillaryLp.DiskSpace
