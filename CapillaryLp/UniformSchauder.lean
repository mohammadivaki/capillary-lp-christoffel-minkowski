import CapillaryLp.CommonTrace
import CapillaryLp.HessianControl
import CapillaryLp.ReflectedEstimate

/-! # A common Schauder estimate without a parity restriction -/
noncomputable section

open Set Metric Filter Topology TauCeti
open scoped NNReal RealInnerProductSpace ContDiff

namespace CapillaryLp.DiskSpace

variable {n : ℕ} {R : ℝ} {α β : ℝ≥0} {x y : E n}

open Matrix
open scoped Matrix.Norms.Elementwise

variable {ι : Type} {A : ι → E n → DualMat n} {U : ι → E n → ℝ} {M K : ℝ≥0}
variable {V : ι → E n → ℝ}

set_option maxHeartbeats 600000 in
theorem Common.schauder (h : Common R α A) (hn : 0 < n) (hR : 0 < R)
    (hα : 0 < α) (ha : α < 1)
    (hc : ∀ i, C2 R (V i)) (hr : ∀ i, Robin R (V i))
    (hv : Uniform α V (disk n R)) (hd : Uniform α (fun i => fderiv ℝ (V i)) (disk n R))
    (ht : Uniform α (principalTrace A V) (disk n R)) :
    Uniform α (fun i => D2 (V i)) (disk n R) := by
  cases n with
  | zero => omega
  | succ n =>
    obtain ⟨l,L,hA⟩ := h.elliptic hR
    obtain ⟨Ka,he⟩ := h.entries hR hα ha.le
    obtain ⟨K,hK⟩ := (h.trace hR hα ha.le hc hr hv hd ht).holder
    obtain ⟨_,B,hB⟩ := hv
    let M := (Ka * R ^ (α:ℝ)).toNNReal
    obtain ⟨C,_,hS⟩ :=
      PDE.exists_holderOnWith_iteratedFDeriv_two_closedBall_of_sum_smul_fderiv_fderiv_add_fderiv_add_mul
        (n:=n) hα ha l L M
    have h₀ : HolderOnWith 0 α (fun _ : E (n+1) => (0:E (n+1))) (ball 0 (2*R)) :=
      HolderOnWith.of_dist_le (by simp)
    have h₁ : HolderOnWith 0 α (fun _ : E (n+1) => (0:ℝ)) (ball 0 (2*R)) :=
      HolderOnWith.of_dist_le (by simp)
    refine hessian_uniform hR hc hd
      (K:=(C * (R ^ (-(2 + (α:ℝ))) * (4*B:ℝ≥0) + K)).toNNReal) ?_
    intro i
    have hu : ∀ x ∈ ball (0:E (n+1)) (2*R), |kelvin R (V i) x| ≤ ((4*B:ℝ≥0):ℝ) :=
      fun _ hx => kelvin_bound hR (hB i).2 (ball_subset_closedBall hx)
    have hk := (of_c2 (hc i) (hr i)).kelvin_cd hR
    have hs := hS (Mb:=0) (Mc:=0) (Mu:=4*B) (K:=K) (Ka:=Ka) hR
      ((hA i).mono_set ball_subset_closedBall) (fun j k => (he i j k).mono ball_subset_closedBall)
      (Real.le_coe_toNNReal _) h₀ (by simp) (by simp) (by simp)
      h₁ (by simp) (by simp) (by simp) hk.contDiffOn hu
      (((hK i).mono ball_subset_closedBall).congr (by
        intro x _
        dsimp only
        rw [contract_eq]
        simp only [D2,e,map_zero,zero_mul,add_zero]))
    have h₂ : C2 R (kelvin R (V i)) := fun _ _ => hk.contDiffAt
    refine HolderOnWith.of_dist_le fun x hx y hy => ?_
    rw [← EK.D2_eq hR h₂ (hc i) kelvin_in hx,← EK.D2_eq hR h₂ (hc i) kelvin_in hy,
      ← iterated_two_dist]
    exact hs.dist_le hx hy

end CapillaryLp.DiskSpace

