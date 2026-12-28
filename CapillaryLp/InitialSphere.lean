import CapillaryLp.PowerEquation
import CapillaryLp.FourthIso

/-! # The spherical linearization at the initial solution in Section 6 -/

noncomputable section

open Set Metric Filter Topology TauCeti Matrix
open scoped NNReal RealInnerProductSpace ContDiff Matrix.Norms.Elementwise

namespace CapillaryLp.DiskSpace

variable {n k : ℕ} {R p : ℝ} {α : ℝ≥0} {u v s φ : E n → ℝ} {x : E n}

namespace InitialSphere

/-- The elementary symmetric function with the index raised by the round metric. -/
def symmetric (k : ℕ) (x : E n) (A : Mat n) :=
  (n.choose k:ℝ) * md k A (gMat x) / (gMat x).det

theorem symmetric_eigen (hk : k ≤ n) {A : Mat n} (ha : A.IsHermitian) :
    symmetric k x A = Matrix.eigenEsymm (raised (gMat x) A) (raised_symm _ ha) k :=
  (raised_esymm (gMat_pos x) ha hk).symm

theorem symmetric_tau (hk : k ≤ n) (hs : ContDiffAt ℝ 2 s x) :
    symmetric k x (tauMat s x) = sigma k (CapillaryLp.lift s) x := by
  have he := sigma_eigen (u:=CapillaryLp.lift s) ((w_cd2 x).mul hs) hk
  rw [← symmetric_eigen hk (tauMat_symm (support_cd2
    (show ContDiffAt ℝ 2 (CapillaryLp.lift s) x from (w_cd2 x).mul hs)))] at he
  rwa [support_lift] at he

def coefficient (k : ℕ) (s : E n → ℝ) (x : E n) (i j : Fin n) :=
  fderiv ℝ (symmetric k x) (tauMat s x) (Matrix.single i j 1)

def linearization (k : ℕ) (s v : E n → ℝ) (x : E n) :=
  ∑ i, ∑ j, coefficient k s x i j * (covHess v x (e i) (e j) + v x * metric x (e i) (e j))

theorem contract (k : ℕ) (s v : E n → ℝ) (x : E n) :
    fderiv ℝ (symmetric k x) (tauMat s x) (tauMat v x) = linearization k s v x := by
  let L := fderiv ℝ (symmetric k x) (tauMat s x)
  calc
    _ = L (∑ i, ∑ j, Matrix.single i j (tauMat v x i j)) :=
      congrArg L (matrix_eq_sum_single (tauMat v x))
    _ = _ := by
      unfold linearization
      rw [map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      change _ = L (Matrix.single i j 1) * tauMat v x i j
      rw [mul_comm,← smul_eq_mul,← map_smul,smul_single,smul_eq_mul,mul_one]

theorem tau_line (hs : ContDiffAt ℝ 2 s x) (hv : ContDiffAt ℝ 2 v x) (t : ℝ) :
    tauMat (s + t • v) x = tauMat s x + t • tauMat v x := by
  have he : CapillaryLp.lift (s + t • v) = CapillaryLp.lift s + t • CapillaryLp.lift v := by
    funext y
    simp [CapillaryLp.lift]
    ring
  have hh : ContDiffAt ℝ 2 (CapillaryLp.lift v) x := (w_cd2 x).mul hv
  rw [tauMat_eq (s:=s+t • v) (hs.add (hv.const_smul t)),tauMat_eq hs,tauMat_eq hv,he,
    Hess_add (show ContDiffAt ℝ 2 (CapillaryLp.lift s) x from (w_cd2 x).mul hs)
      (show ContDiffAt ℝ 2 (t • CapillaryLp.lift v) x from hh.const_smul t),Hess_smul hh,smul_add,smul_comm (w x)⁻¹ t]

theorem variation (hk : k ≤ n) (hs : ContDiffAt ℝ 2 s x) (hv : ContDiffAt ℝ 2 v x) :
    HasDerivAt (fun t : ℝ => sigma k (CapillaryLp.lift (s + t • v)) x)
      (linearization k s v x) 0 := by
  let A := tauMat s x
  let B := tauMat v x
  have hc : ContDiffAt ℝ 2 (symmetric k x) A :=
    (contDiffAt_const.mul (md_cd contDiffAt_id contDiffAt_const k)).div_const _
  have hd : HasFDerivAt (symmetric k x) (fderiv ℝ (symmetric k x) A) (A+(0:ℝ) • B) := by
    rw [zero_smul,add_zero]
    exact (hc.differentiableAt (by norm_num)).hasFDerivAt
  rw [← contract]
  refine (hd.comp_hasDerivAt 0 (affine_deriv A B)).congr_of_eventuallyEq ?_
  filter_upwards with t
  rw [← symmetric_tau hk (s:=s+t • v) (hs.add (hv.const_smul t)),tau_line hs hv]
  rfl

theorem chart (hk : k ≤ n) (hu : ContDiffAt ℝ 2 u x) (hv : ContDiffAt ℝ 2 v x) :
    linearization k (support u) v x = linearOp (sigmaOperator k u) (CapillaryLp.lift v) x := by
  have he := (variation hk (support_cd2 hu) hv).unique
    (spherical_variation hk (support_cd2 hu) hv)
  rwa [lift_support] at he

end InitialSphere

variable {M : HolderModel n R α 4 ℝ} {N : HolderModel n R α 2 ℝ}
    {J : HolderModel n R α 3 ℝ} {O : Operators M N k} {z z₀ : M.Even}

theorem FamilySystem.initial_interior (F : FamilySystem O J p φ) (hk : k ≤ n)
    (hu : Solves R k 1 (psi k p φ 1) u)
    (he : EqOn (M.function z₀) (support u) (disk n R)) (hv : C2 R v)
    (he' : EqOn (M.function z) v (disk n R)) :
    EqOn (N.function (F.linearization 1 z₀ z).1)
      (InitialSphere.linearization k (support u) v) (disk n R) := by
  intro x hx
  let γ (t : ℝ) := z₀ + t • z
  have hγ : HasDerivAt γ z 0 := affine_deriv _ _
  have hs : HasFDerivAt O.S (fderiv ℝ O.S z₀) (γ 0) := by
    rw [show γ 0 = z₀ by simp [γ]]
    exact (O.smooth.differentiable (by simp) _).hasFDerivAt
  have ht := (N.atPoint ⟨x,hx⟩).hasFDerivAt.comp_hasDerivAt 0 (hs.comp_hasDerivAt 0 hγ)
  have hc : C2 R (support u) := fun _ hy => support_cd2 (hu.cap.reg _ hy)
  have hd : N.function (fderiv ℝ O.S z₀ z) x =
      InitialSphere.linearization k (support u) v x := by
    rw [← N.atPoint_apply ⟨x,hx⟩]
    refine ht.unique ((InitialSphere.variation hk (hc _ hx) (hv _ hx)).congr_of_eventuallyEq ?_)
    filter_upwards with t
    rw [Function.comp_apply,Function.comp_apply,N.atPoint_apply]
    have hσ : EvaluatesSigma M N k O.S := O.symmetric
    exact hσ _ _ (fun _ hy => (hc _ hy).add ((hv _ hy).const_smul t))
      (function_line he he' t) hx
  change N.function (fderiv ℝ O.S z₀ z - fderiv ℝ (fun y => F.power (1,y)) z₀ z) x = _
  rw [← N.atPoint_apply ⟨x,hx⟩,map_sub,N.atPoint_apply,N.atPoint_apply,hd,
    F.rhs.deriv O.range (FamilySystem.positive hu.pos he) 1 z hx,sub_self,zero_mul,zero_mul,sub_zero]

end CapillaryLp.DiskSpace
