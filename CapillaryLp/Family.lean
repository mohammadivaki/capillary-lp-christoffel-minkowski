import CapillaryLp.LocalOrder

/-! # Uniform first and second derivative bounds for a compact family -/
noncomputable section

open Set Metric Filter Topology
open scoped RealInnerProductSpace ContDiff

namespace CapillaryLp

variable {n : ℕ} {R : ℝ} {u v : E n → ℝ} {x y : E n}

variable {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] {s : Set Y}
  {F : Y → E n → ℝ} {y₀ : Y}

theorem cd_partial (h : ContDiffAt ℝ 2 (Function.uncurry F) (y₀,x)) :
    ContDiffAt ℝ 1 (Function.uncurry fun y z => fderiv ℝ (F y) z) (y₀,x) := by
  let G (p : Y × E n) := F p.1
  have he : ContDiffAt ℝ 2 (Function.uncurry G) ((y₀,x),x) := by
    exact h.comp ((y₀,x),x) ((contDiffAt_fst.fst).prodMk contDiffAt_snd)
  exact he.fderiv contDiffAt_snd (by norm_num)

theorem family_D2 (h : ∀ y ∈ s, ContDiffAt ℝ 2 (Function.uncurry F) (y,0)) :
    ContinuousOn (fun y => D2 (F y) 0) s := by
  intro p hp
  have he := (cd_partial (h p hp)).fderiv (g := fun _ => 0) (m := 0)
    contDiffAt_const (by norm_num)
  exact he.continuousAt.continuousWithinAt

theorem family_bound (hs : IsCompact s)
    (h : ∀ y ∈ s, ContDiffAt ℝ 2 (Function.uncurry F) (y,0)) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ y ∈ s, ∀ a : E n, ‖a‖ = 1 → -B ≤ D2 (F y) 0 a a := by
  obtain ⟨B,hB⟩ := hs.bddAbove_image (family_D2 h).norm
  refine ⟨max B 0,le_max_right _ _,?_⟩
  intro y hy a ha
  have hh : ‖D2 (F y) 0‖ ≤ B := hB ⟨y,hy,rfl⟩
  have hb := ((D2 (F y) 0 a).le_opNorm a).trans
    (mul_le_mul_of_nonneg_right ((D2 (F y) 0).le_opNorm a) (norm_nonneg _))
  rw [ha,mul_one,mul_one,Real.norm_eq_abs] at hb
  exact (abs_le.mp (hb.trans (hh.trans (le_max_left _ _)))).1

theorem family_slice (h : ContDiffAt ℝ 2 (Function.uncurry F) (y₀,x)) :
    ContDiffAt ℝ 2 (F y₀) x :=
  h.comp x (contDiffAt_const.prodMk contDiffAt_id)

end CapillaryLp

