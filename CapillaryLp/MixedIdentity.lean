import CapillaryLp.Polarization
import CapillaryLp.MixedForm

/-! # The mixed-volume formula for arbitrary capillary supports -/
noncomputable section

open Set Metric Filter Topology
open scoped RealInnerProductSpace ContDiff

namespace CapillaryLp

variable {n : ℕ} {R : ℝ} {u v : E n → ℝ} {x y : E n}

open MeasureTheory ConvexBody Matrix Function

variable {g : E n → ℝ} {k : ℕ}

theorem mixed_integral (hn : 0 < n) (hR : 0 < R) (hg : Cap R g) (hp : Positive R g)
    (X : Fin n → Caps n R) : mixedIntegral g X = mixedSolid g X := by
  let F (Y : Fin n → Caps n R) := mixedIntegral g Y - mixedSolid g Y
  apply sub_eq_zero.mp
  apply polarize (F := F) ⟨g,hg⟩ capSum
  · intro Y σ
    have h1 : mixedIntegral g (Y ∘ σ) = mixedIntegral g Y := by
      refine setIntegral_congr_fun (disk_compact n R).measurableSet fun y _ => ?_
      exact congrArg (g y * ·) (mixedDiscriminant_comp_perm (fun i => Hess (Y i).val y) σ)
    have h2 : mixedSolid g (Y ∘ σ) = mixedSolid g Y := by
      exact congrArg (((n:ℝ)+1) * ·) (cons_symm mixedVolume_comp_perm (solid R g)
        (fun i => solid R (Y i).val) σ)
    unfold F
    rw [h1,h2]
  · intro a b t ht X i
    unfold F
    rw [mixedIntegral_sum hg.reg a b t ht,mixedSolid_sum hn hR a b t ht]
    ring
  · intro a
    apply sub_eq_zero.mpr
    simp only [mixedIntegral,mixedDensity,mixedDiscriminant_const,mixedSolid,firstMV]
    exact (first_variation hn hR a.property hg hp).symm

theorem cons_map {A B : Type*} (f : A → B) (a : A) (X : Fin n → A) :
    (fun i => f ((Fin.cons a X : Fin (n+1) → A) i)) = Fin.cons (f a) (fun i => f (X i)) := by
  funext i
  cases i using Fin.cases <;> simp

theorem mv_cons_update {A : Type*} (a b c d : A) (X : Fin n → A) :
    update (update (Fin.cons c (Fin.cons d X) : Fin (n+2) → A) ⟨0,by omega⟩ a) ⟨1,by omega⟩ b =
      Fin.cons a (Fin.cons b X) := by
  funext i
  cases i using Fin.cases with
  | zero => simp
  | succ i =>
    cases i using Fin.cases with
    | zero => simp
    | succ i =>
      have h : i.succ.succ ≠ (⟨1,by omega⟩ : Fin (n+2)) := by
        intro he
        exact Fin.succ_ne_zero i (Fin.succ_injective _ he)
      rw [update_of_ne h,update_of_ne (show i.succ.succ ≠ (⟨0,by omega⟩ : Fin (n+2)) from Fin.succ_ne_zero _)]
      simp

theorem mv_cons_af (a b : Solid (n+2)) (X : Fin n → Solid (n+2)) :
    mixedVolume (Fin.cons a (Fin.cons a X)) * mixedVolume (Fin.cons b (Fin.cons b X)) ≤
      mixedVolume (Fin.cons a (Fin.cons b X)) ^ 2 := by
  have he := mixedVolume_update_sq_ge_mul (show 2 ≤ n+2 by omega) a b (Fin.cons a (Fin.cons b X))
  rwa [mv_cons_update,mv_cons_update,mv_cons_update] at he

theorem mixed_cons (hR : 0 < R) (a b : Caps (n+1) R) (ha : Positive R a.val)
    (X : Fin n → Caps (n+1) R) :
    mixedIntegral a.val (Fin.cons b X) =
    ((↑(n+1):ℝ)+1) * mixedVolume (Fin.cons (solid R a.val)
      (Fin.cons (solid R b.val) (fun i => solid R (X i).val))) := by
  rw [mixed_integral (by omega) hR a.property ha,mixedSolid,firstMV,
    cons_map (fun v : Caps (n+1) R => solid R v.val)]

theorem mixed_swap (hR : 0 < R) (a b : Caps (n+1) R)
    (ha : Positive R a.val) (hb : Positive R b.val) (X : Fin n → Caps (n+1) R) :
    mixedIntegral a.val (Fin.cons b X) = mixedIntegral b.val (Fin.cons a X) := by
  rw [mixed_cons hR a b ha,mixed_cons hR b a hb,cons_swap mixedVolume_comp_perm]

theorem mixed_af (hR : 0 < R) (a b : Caps (n+1) R)
    (ha : Positive R a.val) (hb : Positive R b.val) (X : Fin n → Caps (n+1) R) :
    mixedIntegral a.val (Fin.cons a X) * mixedIntegral b.val (Fin.cons b X) ≤
      mixedIntegral a.val (Fin.cons b X) ^ 2 := by
  rw [mixed_cons hR a a ha,mixed_cons hR b b hb,mixed_cons hR a b ha,
    mul_mul_mul_comm,← sq,mul_pow]
  exact mul_le_mul_of_nonneg_left (mv_cons_af _ _ _) (sq_nonneg _)


end CapillaryLp

