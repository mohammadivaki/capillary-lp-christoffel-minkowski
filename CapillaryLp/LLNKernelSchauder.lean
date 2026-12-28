import CapillaryLp.LLNKernelScale
import CapillaryLp.LLNEven
import CapillaryLp.LLNRobin
import CapillaryLp.LLNSphere

/-! # The uniform second-order Robin estimate -/
noncomputable section

open Set Metric Filter Topology TauCeti
open scoped NNReal RealInnerProductSpace ContDiff Matrix.Norms.Elementwise

namespace CapillaryLp.DiskSpace.LLN

open HolderModel

variable {ι : Type} {n m : ℕ} {R : ℝ} {α : ℝ≥0}
    {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]

namespace Kernel

variable {F : ι → E n → X} {s a b c : ι → ℝ}
    {U Y G : ι → E n → ℝ} {A : ι → E n → DualMat n}


theorem even_norm_bound (hR : 0 < R) (hα : 0 < α) (h : UniformRegular R α m U)
    (he : ∀ i, EvenOn R (U i)) :
    ∃ (v : ι → (build n R α m ℝ).Even) (B : ℝ), (∀ i, ‖v i‖ ≤ B) ∧
      ∀ i, EqOn ((build n R α m ℝ).function (v i)) (U i) (disk n R) := by
  let M := build n R α m ℝ
  choose v hv using fun i => M.of_even hα (h.regular i) (he i)
  obtain ⟨B,hB⟩ := uniform_build_norm (X:=ℝ) (m:=m) (α:=α) (n:=n) hR (v:=fun i => (v i).val)
    (h.congr fun i => (hv i).symm)
  exact ⟨v,B,hB,hv⟩

theorem robin_estimate (hn : 2 ≤ n) (hr : RangeCondition R α)
    (hu : ∀ i, C2 R (U i)) (he : ∀ i, EvenOn R (U i))
    (hf : UniformRegular R α 0 (fun i => S₁ (U i))) (hg : UniformRegular R α 1 G)
    (hb : ∀ i x, ‖x‖ = R → S₂ R (U i) x = G i x) : UniformRegular R α 2 U := by
  have hn' : 0 < n := by omega
  let N := build n R α 2 ℝ
  let H := build n R α 3 ℝ
  let G₀ := build n R α 0 ℝ
  let L := build n R α 1 ℝ
  obtain ⟨D,hD⟩ := J_exists N H G₀ L hr
  have hi := J_iso hr hn' (fun _ _ => S_solve hn hr) (fun _ => T_solve hn hr) hD
  have hp (i : ι) (x : E n) (hx : x ∈ disk n R) :=
    J_reflect hr.pos (hu i) (hu i) (he i) (hu i) (hu i) (he i) hx
  obtain ⟨f,B,hB,hf'⟩ := even_norm_bound hr.pos hr.low hf
    (fun i _ hx => (congrArg Prod.fst (hp i _ hx)).symm)
  obtain ⟨g,C,hC,hg'⟩ := even_norm_bound hr.pos hr.low hg.symmetric
    (fun i x _ => by simp [evenPart,add_comm])
  let W (i : ι) : Output G₀ L := (f i,L.trace (g i),0)
  let V (i : ι) := D.inverse (W i)
  have heq (i : ι) : D (V i) = W i := hi.inverse.injective (hi.inverse_apply_self _)
  have hv (i : ι) : ‖(V i).1‖ ≤ ‖D.inverse‖ * max B (max (‖L.trace‖ * C) 0) := by
    refine (norm_fst_le (V i)).trans ((D.inverse.le_opNorm _).trans
      (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)))
    simp only [W,Prod.norm_def,norm_zero]
    exact max_le_max (hB i) (max_le_max ((L.trace.le_opNorm _).trans
      (mul_le_mul_of_nonneg_left (hC i) (norm_nonneg _))) le_rfl)
  refine (uniform_rep hr (s:=fun i => (V i).1) hv).congr fun i => ?_
  intro z hz
  refine S_injective hn' hr.pos (rep2 hr (V i).1) (hu i) ?_ ?_ hz
  · intro x hx
    have hh := hD.first (V i).1 (V i).2 _ (rep2 hr _) (rep_eq hr _) hx
    rw [Prod.mk.eta,heq] at hh
    exact hh.symm.trans (hf' i hx)
  · intro x hx
    have hh := hD.second (V i).1 (V i).2 _ (rep2 hr _) (rep_eq hr _) ⟨x,hx⟩
    rw [Prod.mk.eta,heq] at hh
    have he' : G i (-x) = G i x := by
      rw [← hb i _ (by rwa [norm_neg]),← hb i x hx]
      exact (congrArg (fun w : ℝ × ℝ × ℝ => w.2.1) (hp i _ (mem_disk.mpr hx.le))).symm
    refine hh.symm.trans ((L.atRim_apply ⟨x,hx⟩ (g i)).trans
      ((hg' i (mem_disk.mpr hx.le)).trans ?_))
    rw [evenPart,he',hb i x hx]
    ring

end Kernel

end CapillaryLp.DiskSpace.LLN
