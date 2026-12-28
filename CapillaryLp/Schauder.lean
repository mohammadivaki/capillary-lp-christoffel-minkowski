import CapillaryLp.LinearBounds
import TauCeti.Analysis.PDE.Regularity.Hessian.Schauder.Scaled

/-! # Schauder's estimate for the Robin problem -/
noncomputable section

open Set Metric Filter Topology TauCeti
open scoped NNReal RealInnerProductSpace ContDiff

namespace CapillaryLp.DiskSpace

variable {n : ℕ} {R : ℝ} {α β : ℝ≥0} {x y : E n}

open Matrix
open scoped Matrix.Norms.Elementwise

variable {A : E n → DualMat n} {c : E n → ℝ} {T : Lin n R α}

theorem iterated_two_dist (f : E n → ℝ) (x y : E n) :
    dist (iteratedFDeriv ℝ 2 f x) (iteratedFDeriv ℝ 2 f y) = dist (D2 f x) (D2 f y) := by
  simp only [D2,iteratedFDeriv_succ_eq_comp_right,iteratedFDeriv_zero_eq_comp,
    Function.comp_apply,dist_eq_norm,← map_sub,LinearIsometryEquiv.norm_map]

theorem contract_eq (L : DualMat n) (u : E n → ℝ) (x : E n) :
    L (Hess u x) = ∑ i, ∑ j, principal n L i j • D2 u x (e i) (e j) := by
  rw [← contract]
  simp only [Hess_apply,smul_eq_mul]

set_option maxHeartbeats 600000 in
theorem Represents.schauder (h : Represents T A c) (hn : 0 < n) (hR : 0 < R)
    (hα : 0 < α) (ha : α < 1) :
    ∃ B, ∀ v : Normalized T, HolderOnWith B α (D2 (lift v.val)) (disk n R) := by
  cases n with
  | zero => omega
  | succ n =>
    obtain ⟨l,L,hA⟩ := h.principal.uniform hR hα ha.le
    obtain ⟨Ka,he⟩ := h.principal.entries hR hα ha.le
    obtain ⟨K,hK⟩ := h.source hR hα ha.le
    let M := (Ka * R ^ (α:ℝ)).toNNReal
    obtain ⟨C,_,hS⟩ :=
      PDE.exists_holderOnWith_iteratedFDeriv_two_closedBall_of_sum_smul_fderiv_fderiv_add_fderiv_add_mul
        (n:=n) hα ha l L M
    have h₀ : HolderOnWith 0 α (fun _ : E (n+1) => (0:E (n+1))) (ball 0 (2*R)) :=
      HolderOnWith.of_dist_le (by simp)
    have h₁ : HolderOnWith 0 α (fun _ : E (n+1) => (0:ℝ)) (ball 0 (2*R)) :=
      HolderOnWith.of_dist_le (by simp)
    refine ⟨(C * (R ^ (-(2 + (α:ℝ))) * (4:ℝ≥0) + K)).toNNReal,fun v => ?_⟩
    have hu : ∀ x ∈ ball (0:E (n+1)) (2*R), |lift v.val x| ≤ ((4:ℝ≥0):ℝ) := by
      intro x hx
      have hv : ∀ y ∈ disk (n+1) R, |lift v.val y| ≤ 1 :=
        fun y hy => by simpa [Real.norm_eq_abs] using (norm_jet hR v).val y hy
      simpa using lift_bound_outer hR v.val hv (ball_subset_closedBall hx)
    have hs := hS (Mb:=0) (Mc:=0) (Mu:=4) (K:=K) (Ka:=Ka) hR
      (hA.mono_set ball_subset_closedBall) (fun i j => (he i j).mono ball_subset_closedBall)
      (Real.le_coe_toNNReal _) h₀ (by simp) (by simp) (by simp)
      h₁ (by simp) (by simp) (by simp) (lift_cd hR v.val).contDiffOn hu
      (((hK v).mono ball_subset_closedBall).congr (by
        intro x _
        dsimp only
        rw [contract_eq]
        simp only [D2,e,map_zero,zero_mul,add_zero]))
    exact HolderOnWith.of_dist_le fun x hx y hy => by
      rw [← iterated_two_dist]
      exact hs.dist_le hx hy

theorem Represents.normal_bound (h : Represents T A c) (hn : 0 < n) (hR : 0 < R)
    (hα : 0 < α) (ha : α < 1) : ∃ C : ℝ, ∀ v : Normalized T, ‖v.val‖ ≤ C := by
  obtain ⟨K,hK⟩ := h.schauder hn hR hα ha
  exact ⟨_,fun v => jet_norm hR ha.le (norm_jet hR v) (hK v)⟩

end CapillaryLp.DiskSpace

