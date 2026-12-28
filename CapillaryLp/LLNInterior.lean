import CapillaryLp.LLNInteriorJet

/-! # Uniform estimates for the first two components of the remainder in (3.8) -/
noncomputable section

open Set Metric Filter Topology TauCeti
open scoped NNReal RealInnerProductSpace ContDiff Matrix.Norms.Elementwise

namespace CapillaryLp.DiskSpace.LLN

open Wide

variable {ι : Type} {n k : ℕ} {R θ : ℝ} {α : ℝ≥0} {z : E n}
    {M : HolderModel n (Real.tan θ) α 4 ℝ} {N : HolderModel n (Real.tan θ) α 2 ℝ}
    {U : ι → E n → ℝ} {u : E n → ℝ}

namespace Interior

theorem shifted_trace_regular {X Y : Type}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]
    {F : ι → E n → X} {G : ι → E n → Y} {P : X × Y → ℝ}
    (hR : 0 < R) (hP : ContDiff ℝ ∞ P)
    (hf : UniformRegular R α 3 F) (hg : UniformRegular R α 2 G)
    (cf : ∀ i, ∀ x ∈ disk n R, ContDiffAt ℝ 2 (F i) x)
    (cg : ∀ i, ∀ x ∈ disk n R, ContDiffAt ℝ 2 (G i) x) (d : ℝ) :
    UniformRegular R 1 0 (fun i x => S₁ (P ∘ pair (F i) (G i)) x -
      ((∑ j, vertical P (pair (F i) (G i) x) (D2V (G i) x (e j) (e j))) -
        d * vertical P (pair (F i) (G i) x) (G i x))) := by
  have ht := trace_regular hR hP hf hg cf cg
  have hv : ContDiff ℝ ∞ (vertical P) :=
    (hP.fderiv_right (m:=∞) (by simp)).clm_comp contDiff_const
  have ha := ((hf.down.prod hg).lip_base.map hv).ap hg.lip_base
  have hb := ha.map (P:=fun t => d * t) (contDiff_const.mul contDiff_id)
  exact (ht.uniform.add hb).congr fun i x _ => by rw [sub_sub_eq_add_sub]; unfold pair; ring

end Interior

open CapillaryLp.DiskSpace.LLN.Interior

theorem jetInterior_c2 (hθ : Acute θ) (hu : C4 (radius θ) u) (k : ℕ) :
    C2 (radius θ) (jetInterior k u) := by
  rw [jetInterior_eq]
  intro z hz
  have hw := (first_c2 hθ hu hz).prodMk (cd4_D2 (hu _ hz))
  exact ((equation_smooth n k).of_le (by simp : (2 : WithTop ℕ∞) ≤ ∞)).contDiffAt.comp z hw

theorem jetInterior_regular (hθ : Acute θ) (ha : 0 < α) (ha' : α ≤ 1)
    (hu : ∀ i, C4 (radius θ) (U i)) (H : UniformRegular (radius θ) α 4 U) (k : ℕ) :
    UniformRegular (radius θ) α 2 (fun i => jetInterior k (U i)) := by
  have hf := first_regular hθ ha ha' hu H
  have hg := second_regular hθ hu H
  have hv := (hf.down.prod hg).post (equation_smooth n k)
  exact hv

variable (O : Operators M N k) {s : ι → M.Even}

theorem S₁_remainder_regular (hθ : Acute θ)
    (hu : ∀ i, C4 (radius θ) (U i))
    (he : ∀ i, EqOn (M.function (s i)) (U i ∘ changeChart) (disk n (Real.tan θ)))
    (H : UniformRegular (radius θ) α 4 U) (d : ℝ) :
    UniformRegular (radius θ) 1 0 (fun i z =>
      S₁ (jetInterior k (U i)) z - P₁ (A O (s i)) d (U i) z) := by
  have hf := first_regular hθ O.range.low O.range.high.le hu H
  have hg := second_regular hθ hu H
  have ht := shifted_trace_regular (radius_pos (of_acute hθ)) (equation_smooth n k) hf hg
    (fun i _ hz => first_c2 hθ (hu i) hz) (fun i _ hz => cd4_D2 (hu i _ hz)) d
  refine ht.congr ?_
  intro i z hz
  dsimp only
  rw [P₁_fourth (hu i _ hz),jetInterior_eq]
  simp only [equation_vertical O hθ (hu i).c3.c2 (he i) hz,matOf_Hess]

theorem S₂_remainder_regular (hθ : Acute θ)
    (hu : ∀ i, C4 (radius θ) (U i))
    (he : ∀ i, EqOn (M.function (s i)) (U i ∘ changeChart) (disk n (Real.tan θ)))
    (H : UniformRegular (radius θ) α 4 U) :
    UniformRegular (radius θ) 1 1 (fun i z =>
      S₂ (radius θ) (jetInterior k (U i)) z - P₂ (radius θ) (A O (s i)) (U i) z) := by
  have hf := first_regular hθ O.range.low O.range.high.le hu H
  have hg := second_regular hθ hu H
  have ht := normal_regular (radius_pos (of_acute hθ)) (equation_smooth n k) hf hg
    (fun i _ hz => first_c2 hθ (hu i) hz) (fun i _ hz => cd4_D2 (hu i _ hz))
  refine ht.congr ?_
  intro i z hz
  dsimp only
  rw [P₂,jetInterior_eq,equation_vertical O hθ (hu i).c3.c2 (he i) hz]

end CapillaryLp.DiskSpace.LLN
