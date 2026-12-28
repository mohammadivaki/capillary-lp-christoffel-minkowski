import CapillaryLp.Oscillation
import CapillaryLp.Basic

/-! # Comparison of oscillations on a ball -/
noncomputable section

open Set Metric Filter Topology TauCeti.PDE TauCeti.PDE.Capillary
open scoped NNReal RealInnerProductSpace ContDiff

namespace CapillaryLp.EK

variable {n N : ℕ} {R r S ρ h l L B M K J δ γ θ : ℝ} {α : ℝ≥0} {x y z a b : E n}
    {u : E n → ℝ} {A : E n → Mat n} {f g : Fin N → E n → ℝ}

variable {s : Set (E n)} {F G : E n → ℝ}

def gap (F : E n → ℝ) (s : Set (E n)) := sSup (F '' s) - sInf (F '' s)

theorem gap_le (hs : s.Nonempty) (h : ∀ x ∈ s, ∀ y ∈ s, F x - F y ≤ B) :
    gap F s ≤ B := by
  rw [gap,sub_le_iff_le_add]
  apply csSup_le (hs.image F)
  rintro _ ⟨x,hx,rfl⟩
  rw [← sub_le_iff_le_add']
  refine le_csInf (hs.image F) ?_
  rintro _ ⟨y,hy,rfl⟩
  linarith [h x hx y hy]

theorem le_gap (h : ∀ x ∈ s, |F x| ≤ M) (hx : x ∈ s) (hy : y ∈ s) :
    F x - F y ≤ gap F s := by
  have ha : BddAbove (F '' s) := ⟨M,by rintro _ ⟨z,hz,rfl⟩; exact (abs_le.mp (h z hz)).2⟩
  have hb : BddBelow (F '' s) := ⟨-M,by rintro _ ⟨z,hz,rfl⟩; exact (abs_le.mp (h z hz)).1⟩
  exact sub_le_sub (le_csSup ha (mem_image_of_mem _ hx)) (csInf_le hb (mem_image_of_mem _ hy))

theorem osc_bound (hr : 0 < r)
    (h : ∀ i, ∀ y ∈ ball x r, ∀ z ∈ ball x r, f i y - f i z ≤ B) :
    osc f x r ≤ N * B := by
  calc
    _ ≤ ∑ _i : Fin N, B :=
      Finset.sum_le_sum fun i _ => gap_le (nonempty_ball.mpr hr) (h i)
    _ = _ := by simp

theorem osc_sup (hr : 0 < r) (h : ∀ i, ∀ y ∈ ball x r, |f i y| ≤ M) :
    osc f x r ≤ N * (2*M) := by
  apply osc_bound hr
  intro i y hy z hz
  linarith [(abs_le.mp (h i y hy)).2,(abs_le.mp (h i z hz)).1]

theorem osc_pair (h : ∀ i, ∀ y ∈ ball x r, |f i y| ≤ M)
    (hy : y ∈ ball x r) (hz : z ∈ ball x r) (i : Fin N) :
    |f i y - f i z| ≤ osc f x r := by
  have hn (j : Fin N) (_ : j ∈ Finset.univ) : 0 ≤ gap (f j) (ball x r) := by
    simpa using le_gap (h j) hy hy
  have he : gap (f i) (ball x r) ≤ osc f x r :=
    Finset.single_le_sum hn (Finset.mem_univ _)
  exact (abs_sub_le_iff.mpr ⟨le_gap (h i) hy hz,le_gap (h i) hz hy⟩).trans he

theorem osc_compare (hr : 0 < r) (h : ∀ i, ∀ y ∈ ball x r, |g i y| ≤ M)
    (he : ∀ i, ∀ y ∈ ball x r, |f i y - g i y| ≤ B) :
    osc f x r ≤ osc g x r + N * (2*B) := by
  calc
    _ ≤ ∑ i, (gap (g i) (ball x r) + 2*B) := by
      refine Finset.sum_le_sum fun i _ => gap_le (nonempty_ball.mpr hr) ?_
      intro y hy z hz
      linarith only [le_gap (h i) hy hz,(abs_le.mp (he i y hy)).2,(abs_le.mp (he i z hz)).1]
    _ = _ := by simp [Finset.sum_add_distrib,osc,gap]

end CapillaryLp.EK

