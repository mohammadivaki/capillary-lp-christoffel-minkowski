import CapillaryLp.LLNFormulaLinear

/-! # Equivariance of (3.1), (3.2) and (3.8) under central reflection -/

noncomputable section

open Set Metric Filter Topology
open scoped NNReal RealInnerProductSpace ContDiff Matrix.Norms.Elementwise

namespace CapillaryLp.DiskSpace.LLN

variable {n : ℕ} {R N : ℝ} {u v y h : E n → ℝ} {x a : E n}
    {A : E n → DualMat n} {β : E n → E n}


private theorem diff_reflect {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f g : E n → F} (hR : 0 < R) (hx : x ∈ disk n R)
    (hf : DifferentiableAt ℝ f (-x)) (hg : DifferentiableAt ℝ g x)
    (he : ∀ z ∈ disk n R, f (-z) = g z) :
    fderiv ℝ g x = -fderiv ℝ f (-x) := by
  let L : E n →L[ℝ] E n := -(ContinuousLinearMap.id ℝ _)
  have hc := (show DifferentiableAt ℝ f (L x) from hf).hasFDerivAt.comp x L.hasFDerivAt
  have hh : fderiv ℝ g x = (fderiv ℝ f (L x)).comp L :=
    (disk_unique n hR _ hx).eq hg.hasFDerivAt.hasFDerivWithinAt
      (hc.hasFDerivWithinAt.congr (fun z hz => (he z hz).symm) (he x hx).symm)
  rw [hh]
  ext a
  exact map_neg (fderiv ℝ f (-x)) a

variable (hR : 0 < R)
include hR

theorem D_reflect (hu : C2 R u) (hv : C2 R v) (he : EqOn (reflect u) v (disk n R))
    (hx : x ∈ disk n R) : fderiv ℝ v x = -fderiv ℝ u (-x) :=
  diff_reflect hR hx (hu.diff (by simpa using hx)) (hv.diff hx) (fun _ hz => he hz)

theorem D2_reflect (hu : C2 R u) (hv : C2 R v) (he : EqOn (reflect u) v (disk n R))
    (hx : x ∈ disk n R) : D2 v x = D2 u (-x) := by
  have hh := diff_reflect (f:=-fderiv ℝ u) hR hx
    (hu.diffD (by simpa using hx)).neg (hv.diffD hx)
    (fun _ hz => (D_reflect hR hu hv he hz).symm)
  rw [fderiv_neg,neg_neg] at hh
  exact hh

theorem D3_reflect (hu : C3 R u) (hv : C3 R v) (he : EqOn (reflect u) v (disk n R))
    (hx : x ∈ disk n R) : D3 v x = -D3 u (-x) :=
  diff_reflect hR hx ((cd3_D2 (hu _ (by simpa using hx))).differentiableAt one_ne_zero)
    ((cd3_D2 (hv _ hx)).differentiableAt one_ne_zero)
    (fun _ hz => (D2_reflect hR hu.c2 hv.c2 he hz).symm)

theorem Hess_reflect (hu : C2 R u) (hv : C2 R v) (he : EqOn (reflect u) v (disk n R))
    (hx : x ∈ disk n R) : Hess v x = Hess u (-x) := by
  ext i j
  rw [Hess_apply,Hess_apply,D2_reflect hR hu hv he hx]

theorem lap_reflect (hu : C2 R u) (hv : C2 R v) (he : EqOn (reflect u) v (disk n R)) :
    EqOn (reflect (lap u)) (lap v) (disk n R) := by
  intro x hx
  simp only [reflect,lap,D2_reflect hR hu hv he hx]

theorem tangentialLap_reflect (hu : C2 R u) (hv : C2 R v)
    (he : EqOn (reflect u) v (disk n R)) (hx : x ∈ disk n R) :
    tangentialLap R v x = tangentialLap R u (-x) := by
  have hl : lap u (-x) = lap v x := lap_reflect hR hu hv he hx
  rw [tangentialLap,tangentialLap,hl,D2_reflect hR hu hv he hx,D_reflect hR hu hv he hx]
  simp

omit hR in
theorem tangentialLap_neg (R : ℝ) (u : E n → ℝ) (x : E n) :
    tangentialLap R (-u) x = -tangentialLap R u x := by
  have h : D2 (-u) x = -D2 u x := by
    rw [D2,show fderiv ℝ (-u) = -fderiv ℝ u from funext fun _ => fderiv_neg,fderiv_neg]
  simp [tangentialLap,lap,h]
  ring

theorem tangentialLap_directional_reflect (hu : C3 R u) (hv : C3 R v)
    (he : EqOn (reflect u) v (disk n R)) (hx : x ∈ disk n R) (a : E n) :
    tangentialLap R (directional a v) x = -tangentialLap R (directional a u) (-x) := by
  have hh : EqOn (reflect (directional a u)) (-(directional a v)) (disk n R) := by
    intro z hz
    simp [reflect,directional,D_reflect hR hu.c2 hv.c2 he hz]
  have hi := tangentialLap_reflect (v := -(directional a v)) hR (directional_c2 hu a)
    (fun _ hz => (directional_c2 hv a _ hz).neg) hh hx
  rw [tangentialLap_neg] at hi
  exact neg_eq_iff_eq_neg.mp hi

theorem J_reflect {f g : E n → ℝ} (hy : C2 R y) (hf : C2 R f) (ey : EqOn (reflect y) f (disk n R))
    (hh : C2 R h) (hg : C2 R g) (eh : EqOn (reflect h) g (disk n R)) (hx : x ∈ disk n R) :
    J R f g x = J R y h (-x) := by
  have hl : lap y (-x) = lap f x := lap_reflect hR hy hf ey hx
  have hy' : y (-x) = f x := ey hx
  have hh' : h (-x) = g x := eh hx
  rw [J,J,S₁,S₁,S₂,S₂,T,T,D_reflect hR hy hf ey hx,tangentialLap_reflect hR hh hg eh hx,
    hl,hy',hh']
  simp

theorem P_reflect (hA : ∀ z ∈ disk n R, A (-z) = A z) (hβ : ∀ z ∈ disk n R, β (-z) = -β z)
    (hu : C4 R u) (hv : C4 R v) (he : EqOn (reflect u) v (disk n R))
    (hx : x ∈ disk n R) (N : ℝ) :
    P R A β N v x = P R A β N u (-x) := by
  have h₁ : Hess (lap v) x = Hess (lap u) (-x) :=
    Hess_reflect hR (lap_c2 hu) (lap_c2 hv) (lap_reflect hR hu.c3.c2 hv.c3.c2 he) hx
  have h₂ : u (-x) = v x := he hx
  rw [P,P,P₁,P₁,P₂,P₂,P₃,P₃,hA x hx,hβ x hx,h₁,Hess_reflect hR hu.c3.c2 hv.c3.c2 he hx,
    D3_reflect hR hu.c3 hv.c3 he hx,D_reflect hR hu.c3.c2 hv.c3.c2 he hx,h₂]
  simp [tangentialLap_directional_reflect hR hu.c3 hv.c3 he hx]

theorem J_even (hy : C2 R y) (ey : EvenOn R y) (hh : C2 R h) (eh : EvenOn R h)
    (hx : x ∈ disk n R) : J R y h (-x) = J R y h x :=
  (J_reflect hR hy hy (fun _ hz => ey _ hz) hh hh (fun _ hz => eh _ hz) hx).symm

theorem P_even (hA : ∀ z ∈ disk n R, A (-z) = A z) (hβ : ∀ z ∈ disk n R, β (-z) = -β z)
    (hu : C4 R u) (he : EvenOn R u) (hx : x ∈ disk n R) (N : ℝ) :
    P R A β N u (-x) = P R A β N u x :=
  (P_reflect hR hA hβ hu hu (fun _ hz => he _ hz) hx N).symm

theorem J_odd (hy : C2 R y) (ey : ∀ z ∈ disk n R, y (-z) = -y z)
    (hh : C2 R h) (eh : ∀ z ∈ disk n R, h (-z) = -h z)
    (hx : x ∈ disk n R) : J R y h (-x) = -J R y h x := by
  have hf : C2 R (-y) := fun _ hz => (hy _ hz).neg
  have hg : C2 R (-h) := fun _ hz => (hh _ hz).neg
  have he := J_reflect hR hy hf (fun _ hz => ey _ hz) hh hg (fun _ hz => eh _ hz) hx
  have hz : ContDiffAt ℝ 2 (0 : E n → ℝ) x := contDiffAt_const
  have hj : J R (0 : E n → ℝ) 0 x = 0 := by
    simpa using J_linear hz hz hz hz R 1
  rw [← he]
  simpa only [zero_add,hj,neg_one_smul] using J_linear hz (hy _ hx) hz (hh _ hx) R (-1)

theorem P_odd (hA : ∀ z ∈ disk n R, A (-z) = A z) (hβ : ∀ z ∈ disk n R, β (-z) = -β z)
    (hu : C4 R u) (he : ∀ z ∈ disk n R, u (-z) = -u z) (hx : x ∈ disk n R) (N : ℝ) :
    P R A β N u (-x) = -P R A β N u x := by
  have hv : C4 R (-u) := fun _ hz => (hu _ hz).neg
  have hp := P_reflect hR hA hβ hu hv (fun _ hz => he _ hz) hx N
  have hz : ContDiffAt ℝ 4 (0 : E n → ℝ) x := contDiffAt_const
  have hj : P R A β N (0 : E n → ℝ) x = 0 := by
    simpa using P_linear hz hz R A β N 1
  rw [← hp]
  simpa only [zero_add,hj,neg_one_smul] using P_linear hz (hu _ hx) R A β N (-1)

end CapillaryLp.DiskSpace.LLN
