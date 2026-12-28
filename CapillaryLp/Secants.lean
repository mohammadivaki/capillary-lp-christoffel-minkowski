import CapillaryLp.ClosedAlgebra

/-! # Uniform Hölder estimates for difference quotients -/
noncomputable section

open Set Metric Filter Topology TauCeti
open scoped NNReal RealInnerProductSpace ContDiff

namespace CapillaryLp.DiskSpace

variable {ι : Type} {n : ℕ} {R : ℝ} {α : ℝ≥0} {x y : E n}
    {X Y Z : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {f f' : E n → X} {g : E n → Y} {D : E n → E n →L[ℝ] X} {m j : ℕ}
    {u v : E n → ℝ} {a b : E n}

variable {F H : ι → E n → X} {G : ι → E n → Y}
    {r t : ℝ} {T : ι → ℝ} {Φ : ℝ → E n → E n}


theorem secant_le {f g : ℝ → X} {D : ℝ} (ht : t ∈ Ioc 0 r)
    (hd : ∀ s ∈ Icc 0 r, HasDerivAt f (g s) s)
    (hg : ∀ s ∈ Icc 0 r, ‖g s‖ ≤ D) : ‖t⁻¹ • (f t - f 0)‖ ≤ D := by
  have hp := ht.1
  have hh := norm_image_sub_le_of_norm_deriv_le_segment'
    (fun s hs => (hd s hs).hasDerivWithinAt) (fun s hs => hg s (Ico_subset_Icc_self hs)) t
      (Ioc_subset_Icc_self ht)
  rw [norm_smul,Real.norm_of_nonneg (by positivity),inv_mul_le_iff₀ hp,mul_comm]
  simpa only [sub_zero] using hh

def quotient (T : ι → ℝ) (P : ι → ℝ → E n → X) (i : ι) (x : E n) :=
  (T i)⁻¹ • (P i (T i) x - P i 0 x)

theorem uniform_quotient {P Q : ι → ℝ → E n → X} (ht : ∀ i, T i ∈ Ioc 0 r)
    (hd : ∀ i, ∀ x ∈ disk n R, ∀ s ∈ Icc 0 r, HasDerivAt (fun t => P i t x) (Q i s x) s)
    (hg : Uniform α (fun p : ι × Icc 0 r => Q p.1 p.2) (disk n R)) :
    Uniform α (quotient T P) (disk n R) := by
  obtain ⟨K,M,h⟩ := hg
  refine ⟨K,M,fun i => ⟨HolderOnWith.of_dist_le (fun x hx y hy => ?_),fun x hx => ?_⟩⟩
  · rw [dist_eq_norm,quotient,quotient,← smul_sub,sub_sub_sub_comm]
    exact secant_le (f:=fun t => P i t x - P i t y) (g:=fun t => Q i t x - Q i t y) (ht i)
      (fun s hs => (hd i x hx s hs).sub (hd i y hy s hs))
      (fun s hs => by rw [← dist_eq_norm]; exact (h (i,⟨s,hs⟩)).1.dist_le hx hy)
  exact secant_le (f:=fun t => P i t x) (g:=fun t => Q i t x) (ht i) (hd i x hx)
    (fun s hs => (h (i,⟨s,hs⟩)).2 x hx)

omit [NormedSpace ℝ X] [NormedSpace ℝ Y] in
theorem uniform_slice_general {s : Set Y} (hs : IsCompact s) {P : ℝ → Y → X} (hα : 0 < α) (ht : ∀ i, T i ∈ Icc 0 r)
    (hh : Holds α (Function.uncurry P) (Icc 0 r ×ˢ s)) :
    Uniform α (fun i => P (T i)) s := by
  obtain ⟨M,hM⟩ := (isCompact_Icc.prod hs).exists_bound_of_continuousOn (hh.cont hα)
  obtain ⟨K,hK⟩ := hh
  refine ⟨K,M.toNNReal,fun i => ⟨HolderOnWith.of_dist_le (fun x hx y hy => ?_),
    fun _ hx => (hM (T i,_) ⟨ht i,hx⟩).trans (Real.le_coe_toNNReal _)⟩⟩
  simpa only [Function.uncurry_apply_pair,Prod.dist_eq,dist_self,max_eq_right dist_nonneg] using
    hK.dist_le (show (T i,x) ∈ Icc 0 r ×ˢ s from ⟨ht i,hx⟩)
      (show (T i,y) ∈ Icc 0 r ×ˢ s from ⟨ht i,hy⟩)


omit [NormedSpace ℝ X] in
theorem uniform_slice {P : ℝ → E n → X} (hα : 0 < α) (ht : ∀ i, T i ∈ Icc 0 r)
    (hh : Holds α (Function.uncurry P) (Icc 0 r ×ˢ disk n R)) :
    Uniform α (fun i => P (T i)) (disk n R) :=
  uniform_slice_general (disk_compact n R) hα ht hh

end CapillaryLp.DiskSpace

