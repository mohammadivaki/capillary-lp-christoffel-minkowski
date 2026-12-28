import CapillaryLp.Hessian
import CapillaryLp.Binomial
import PaperLib.Geometry.Convex.MixedVolume.MixedDiscriminant

/-! # Mixed discriminants of the two Hessians -/
noncomputable section

open Set Metric Filter Topology
open scoped RealInnerProductSpace ContDiff

namespace CapillaryLp

variable {n : ℕ} {R : ℝ} {u v : E n → ℝ} {x y : E n}

open Matrix

def md (k : ℕ) (A B : Mat n) : ℝ := mixedDiscriminant (copies n k A B)

theorem md_pos {A B : Mat n} (ha : A.PosDef) (hb : B.PosDef) (k : ℕ) :
    0 < md k A B := by
  apply mixedDiscriminant_pos_of_posDef
  intro i
  unfold copies
  split <;> assumption

theorem md_nonneg {A B : Mat n} (ha : A.PosSemidef) (hb : B.PosSemidef) (k : ℕ) :
    0 ≤ md k A B := by
  apply mixedDiscriminant_nonneg_of_posSemidef
  intro i
  unfold copies
  split <;> assumption

@[simp] theorem md_zero (A B : Mat n) : md 0 A B = B.det := by
  rw [md,copies_zero,mixedDiscriminant_const]

@[simp] theorem md_top (A B : Mat n) : md n A B = A.det := by
  rw [md,copies_full,mixedDiscriminant_const]

@[simp] theorem md_self (A : Mat n) (k : ℕ) : md k A A = A.det := by
  rw [md,copies_self,mixedDiscriminant_const]

theorem det_binomial (A B : Mat n) (t : ℝ) :
    (B + t • A).det = ∑ k ∈ Finset.range (n+1), (n.choose k : ℝ) * md k A B * t^k := by
  rw [← mixedDiscriminant_const]
  exact binomial mixedDiscriminant_comp_perm (fun X i => by
    rw [mixedDiscriminant_update_add,mixedDiscriminant_update_smul])

theorem md_smul (k : ℕ) (hk : k ≤ n) (A B : Mat n) (t : ℝ) :
    md k (t • A) B = t^k * md k A B := by
  have he (r : ℝ) (_hr : 0 < r) :
      ∑ j ∈ Finset.range (n+1), (n.choose j : ℝ) * md j (t • A) B * r^j =
      ∑ j ∈ Finset.range (n+1), (n.choose j : ℝ) * (t^j * md j A B) * r^j := by
    rw [← det_binomial,smul_smul,det_binomial]
    exact Finset.sum_congr rfl fun j _ => by rw [mul_pow]; ring
  exact mul_left_cancel₀ (Nat.cast_ne_zero.mpr (Nat.choose_pos hk).ne') (coeff_unique he hk)

theorem mixed_cont {X : Type*} [TopologicalSpace X] {S : Set X}
    {A : X → Fin n → Mat n} (ha : ∀ i, ContinuousOn (fun x => A x i) S) :
    ContinuousOn (fun x => mixedDiscriminant (A x)) S := by
  let f (I : Finset (Fin n)) (x : X) := (-1 : ℝ) ^ (n - I.card) * (∑ i ∈ I, A x i).det
  refine (continuousOn_const (c := 1 / (n.factorial : ℝ))).mul
    (continuousOn_finsetSum (f := f) Finset.univ fun I _ => ?_)
  refine (continuousOn_const (c := (-1 : ℝ) ^ (n - I.card))).mul ?_
  have hc : ContinuousOn (fun x => ∑ i ∈ I, A x i) S :=
    continuousOn_finsetSum (f := fun i x => A x i) I fun i _ => ha i
  exact continuous_id.matrix_det.comp_continuousOn hc

theorem md_cont {X : Type*} [TopologicalSpace X] {S : Set X}
    {A B : X → Mat n} (ha : ContinuousOn A S) (hb : ContinuousOn B S) (k : ℕ) :
    ContinuousOn (fun x => md k (A x) (B x)) S := by
  apply mixed_cont (A := fun x => copies n k (A x) (B x))
  intro i
  by_cases h : i.val < k <;> simp [copies,h,ha,hb]

def mixedHess (k : ℕ) (u v : E n → ℝ) (x : E n) : ℝ := md k (Hess u x) (Hess v x)

theorem mixedHess_cont (hu : C2 R u) (hv : C2 R v) (k : ℕ) :
    ContinuousOn (mixedHess k u v) (disk n R) := md_cont hu.Hess_cont hv.Hess_cont k

theorem mixedHess_pos (hu : Cap R u) (hv : Cap R v) (k : ℕ) (hx : x ∈ disk n R) :
    0 < mixedHess k u v x := md_pos (hu.Hess_posDef hx) (hv.Hess_posDef hx) k


end CapillaryLp

