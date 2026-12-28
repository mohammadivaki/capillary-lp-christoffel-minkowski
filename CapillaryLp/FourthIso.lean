import CapillaryLp.Fourth

/-! # Lemma 6.1 for both Hölder spaces -/
noncomputable section

open Set Metric Filter Topology TauCeti
open scoped NNReal RealInnerProductSpace ContDiff

namespace CapillaryLp.DiskSpace

variable {ι : Type} {n : ℕ} {R : ℝ} {α : ℝ≥0} {x y : E n}
    {X Y Z : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {f f' : E n → X} {g : E n → Y} {D : E n → E n →L[ℝ] X} {m j : ℕ}
    {u v : E n → ℝ} {a b : E n}

open Matrix HolderModel
open scoped Matrix.Norms.Elementwise

variable {A : E n → DualMat n} {B : E n → ℝ} {k : ℕ}


theorem Background.upgrade_second (h : Background R k u) (hr : RangeCondition R α)
    (hi : HomogeneousIso R α 0 (sigmaOperator k u)) :
    HomogeneousIso R α 2 (sigmaOperator k u) := by
  refine ⟨hi.kernel,?_⟩
  intro f hf he
  obtain ⟨v,hv,hv',he',hb,hl⟩ := hi.solve f hf.down.down he
  have ha := sigmaOperator_principal hr h.smooth h.even h.cap h.low h.high
  have hs := (sigmaOperator_data hr.pos h.smooth h.even k).smooth
  have hn := lt_of_le_of_lt (Nat.zero_le k) h.high
  exact ⟨v,hv,linear_four hr hn ha hs hv hb hv' (hf.congr hl.symm),he',hb,hl⟩

theorem Background.hom_fourth (h : Background R k u) (hr : RangeCondition R α) :
    HomogeneousIso R α 2 (sigmaOperator k u) :=
  h.upgrade_second hr (h.hom_second hr)

theorem Background.both (h : Background R k u) (hr : RangeCondition R α)
    (hm : m = 2 ∨ m = 4) : LinearizedIso R k α (m-2) u := by
  rcases hm with rfl|rfl
  · exact h.isomorphism hr (h.hom_second hr)
  exact h.isomorphism hr (h.hom_fourth hr)

/-- The linearization at the even solution for p = 1, including the boundary term. -/
theorem lemma_6_1 {θ : ℝ} {φ : E n → ℝ} {X : E n → Space n} (hθ : Acute θ)
    (hk : 1 ≤ k) (hkn : k < n) (hα : 0 < α) (hα' : α < 1) (hm : m = 2 ∨ m = 4)
    (hX : GeometricSolution θ k 1 φ X) :
    LinearizedIso (Real.tan θ) k α (m-2) (affineSupport X) := by
  have hs := hX.solves (lt_of_le_of_lt (Nat.zero_le k) hkn) hθ hkn.le
  have h : Background (Real.tan θ) k (affineSupport X) :=
    ⟨hk,hkn,hX.gauss.affine_smooth,hs.cap,hs.pos,affine_even hX.even⟩
  exact h.both ⟨hθ.tan_pos,hα,hα'⟩ hm


end CapillaryLp.DiskSpace

