import CapillaryLp.JetSum
import CapillaryLp.Diagonal
import CapillaryLp.Slot

/-! # The mixed discriminant along the quadratic approximation to an inverse -/
noncomputable section

open Set Metric Filter Topology
open scoped RealInnerProductSpace ContDiff

namespace CapillaryLp

variable {n : ℕ} {R : ℝ} {u v : E n → ℝ} {x y : E n}

open Matrix
open scoped Matrix.Norms.Elementwise

open Finset
variable {k : ℕ} {H P Y : Mat n}

theorem mixed_jet (s : Finset (Fin n)) (b : Fin n → ℝ) (C : Fin n → Mat n)
    (hc : ∀ i, (C i).PosSemidef) :
    JetBound s.card (fun t => mixedDiscriminant
      (fun i => (if i ∈ s then pf (b i) t else 1) • C i)) := by
  have he (t : ℝ) : mixedDiscriminant (fun i => (if i ∈ s then pf (b i) t else 1) • C i) =
      (∏ i ∈ s, pf (b i) t) * mixedDiscriminant C := by
    have hh := (discriminantMap n).map_smul_univ (fun i => if i ∈ s then pf (b i) t else 1) C
    simpa only [RingHom.id_apply,smul_eq_mul,← Finset.prod_filter,filter_mem_eq_inter,
      Finset.univ_inter] using! hh
  simp_rw [he]
  exact (JetBound.prod s b).mul (mixedDiscriminant_nonneg_of_posSemidef hc)

theorem md_jet_sum (hn : 0 < n) (hk : k ≤ n) (hp : P.PosSemidef)
    (b : Fin n → ℝ) (C : Fin n → Mat n) (hc : ∀ i, (C i).PosSemidef) :
    JetBound k (fun t => md k (∑ j, pf (b j) t • C j) P) := by
  let s := univ.filter (fun i : Fin n => i.val < k)
  let A (i j : Fin n) := if i ∈ s then C j else (n:ℝ)⁻¹ • P
  let B (r : Fin n → Fin n) (t : ℝ) :=
    mixedDiscriminant (fun i => (if i ∈ s then pf (b (r i)) t else 1) • A i (r i))
  have he (t : ℝ) : md k (∑ j, pf (b j) t • C j) P = ∑ r, B r t := by
    let T (i j : Fin n) := (if i ∈ s then pf (b j) t else 1) • A i j
    have ht : copies n k (∑ j, pf (b j) t • C j) P = fun i => ∑ j, T i j := by
      funext i
      by_cases hi : i.val < k
      · simp [copies,T,A,s,hi]
      · have h0 : (n:ℝ) ≠ 0 := (Nat.cast_pos.mpr hn).ne'
        simp [copies,T,A,s,hi,← Nat.cast_smul_eq_nsmul ℝ,smul_smul,h0]
    rw [md,ht]
    exact (discriminantMap n).map_sum (α := fun _ => Fin n) T
  simp_rw [he]
  refine JetBound.sum _ B fun r => ?_
  have ha (i : Fin n) : (A i (r i)).PosSemidef := by
    unfold A
    split
    · exact hc _
    · exact hp.smul (by positivity)
  have h := mixed_jet s (fun i => b (r i)) (fun i => A i (r i)) ha
  rw [show s.card = k from card_initial hk] at h
  exact h

theorem md_inverse_jet (hk : 1 ≤ k) (hkn : k ≤ n)
    (hh : H.PosDef) (hp : P.PosSemidef) (hy : Y.IsHermitian) :
    JetBound k (fun t : ℝ => md k (H + t • Y + t^2 • (Y * H⁻¹ * Y)) P) := by
  obtain ⟨J,d,h1,h2,h3⟩ := simultaneous hh hy
  let C (i : Fin n) := vecMulVec (fun j => J j i) (fun j => J j i)
  have he (t : ℝ) : H + t • Y + t^2 • (Y * H⁻¹ * Y) = ∑ i, pf (d i) t • C i := by
    have h0 : H = ∑ i, (1:ℝ) • C i := by
      rw [h1]
      simpa [C] using congr_diag_sum J (fun _ => 1)
    rw [h3,h0,h2,congr_diag_sum,congr_diag_sum,smul_sum,smul_sum,← sum_add_distrib,
      ← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    simp only [C,pf,add_smul,smul_smul]
  simp_rw [he]
  exact md_jet_sum (by omega) hkn hp d C (fun _ => posSemidef_vecMulVec_self _)

end CapillaryLp

