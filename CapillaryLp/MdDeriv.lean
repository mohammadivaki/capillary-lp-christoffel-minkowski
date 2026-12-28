import CapillaryLp.Slot
import CapillaryLp.SweepVolume

/-! # Differentiation of a mixed determinant -/
noncomputable section

open Set Metric Filter Topology
open scoped RealInnerProductSpace ContDiff

namespace CapillaryLp

variable {n : ℕ} {R : ℝ} {u v : E n → ℝ} {x y : E n}

open Matrix
open scoped Matrix.Norms.Elementwise

open Finset

variable {k : ℕ} {A B A' B' : Mat n}

theorem disc_deriv (hk : k ≤ n) (A B A' B' : Mat n) :
    (disc n).linearDeriv (copies n k A B) (copies n k A' B') =
      (k:ℝ) * slot k A B A' + ((n-k:ℕ):ℝ) * slot (n-k) B A B' := by
  rw [ContinuousMultilinearMap.linearDeriv_apply]
  let S := univ.filter (fun i : Fin n => i.val < k)
  have he (i : Fin n) : disc n (Function.update (copies n k A B) i (copies n k A' B' i)) =
      if i ∈ S then slot k A B A' else slot (n-k) B A B' := by
    rw [disc_apply]
    by_cases hi : i.val < k
    · rw [show copies n k A' B' i = A' from ite_eq_left hi,slot_at hk A B A' hi,
        ite_eq_left (show i ∈ S by simp [S,hi])]
    · rw [show copies n k A' B' i = B' from ite_eq_right hi,slot_last hk A B B' (le_of_not_gt hi),
        ite_eq_right (show i ∉ S by simp [S,hi])]
  simp_rw [he]
  have hc : S.card = k := card_initial hk
  rw [← sum_filter_add_sum_filter_not univ (· ∈ S)]
  have hv : univ.filter (· ∈ S) = S := by ext; simp
  have ht : univ.filter (fun i => i ∉ S) = Finset.univ \ S := by ext; simp
  rw [hv,ht]
  have h1 : (∑ i ∈ S, if i ∈ S then slot k A B A' else slot (n-k) B A B') =
      ∑ _i ∈ S, slot k A B A' := sum_congr rfl fun _ hi => ite_eq_left hi
  have h2 : (∑ i ∈ Finset.univ \ S, if i ∈ S then slot k A B A' else slot (n-k) B A B') =
      ∑ _i ∈ Finset.univ \ S, slot (n-k) B A B' := sum_congr rfl fun _ hi => ite_eq_right (mem_sdiff.mp hi).2
  rw [h1,h2,sum_const,sum_const,card_sdiff_of_subset (subset_univ _),hc,
    card_univ,Fintype.card_fin,nsmul_eq_mul,nsmul_eq_mul]

theorem md_hasDeriv {U V : ℝ → Mat n} {t : ℝ} (hk : k ≤ n)
    (hu : HasDerivAt U A' t) (hv : HasDerivAt V B' t) :
    HasDerivAt (fun s => md k (U s) (V s))
      ((k:ℝ) * slot k (U t) (V t) A' + ((n-k:ℕ):ℝ) * slot (n-k) (V t) (U t) B') t := by
  have he : HasDerivAt (fun s => copies n k (U s) (V s)) (copies n k A' B') t := by
    refine hasDerivAt_pi.mpr fun i => ?_
    by_cases hi : i.val < k
    · simp only [copies,hi,ite_true]; exact hu
    · simp only [copies,hi,ite_false]; exact hv
  rw [← disc_deriv hk]
  exact ((disc n).hasFDerivAt _).comp_hasDerivAt t he

theorem md_cd {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {U V : F → Mat n} {x : F} {m : WithTop ℕ∞}
    (hu : ContDiffAt ℝ m U x) (hv : ContDiffAt ℝ m V x) (k : ℕ) :
    ContDiffAt ℝ m (fun y => md k (U y) (V y)) x := by
  have h : ContDiffAt ℝ m (fun y => copies n k (U y) (V y)) x := by
    refine contDiffAt_pi.mpr fun i => ?_
    by_cases hi : i.val < k
    · simp only [copies,hi,ite_true]; exact hu
    · simp only [copies,hi,ite_false]; exact hv
  exact (disc n).contDiff.contDiffAt.comp x h

theorem slot_trace_bound (hk : 1 ≤ k) (hkn : k ≤ n) (ha : A.PosDef) (hb : B.PosDef)
    {c : ℝ} (hc : 1 ≤ c) (hs : md k A B ≤ c * B.det) :
    md k A B ≤ c * slot k A B B := by
  have h := slot_power hk hkn ha hb hb
  rw [md_self] at h
  have hp := md_pos ha hb k
  have hl : 0 < slot k A B B := by rw [slot_right hk hkn]; exact md_pos ha hb _
  have hc0 := zero_lt_one.trans_le hc
  apply le_of_pow_le_pow_left₀ (by omega : k ≠ 0) (by positivity)
  have he : c ≤ c^k := by simpa using pow_le_pow_right₀ hc hk
  calc
    _ = md k A B ^ (k-1) * md k A B := by rw [← pow_succ,Nat.sub_add_cancel hk]
    _ ≤ md k A B ^ (k-1) * (c * B.det) := mul_le_mul_of_nonneg_left hs (by positivity)
    _ = c * (md k A B ^ (k-1) * B.det) := by ring
    _ ≤ c^k * slot k A B B ^ k := mul_le_mul he h (by have := hb.det_pos; positivity) (by positivity)
    _ = _ := (mul_pow _ _ _).symm


end CapillaryLp

