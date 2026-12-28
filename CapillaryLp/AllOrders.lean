import CapillaryLp.NormalRecovery

/-! # Bounds for the iterated Fréchet derivatives of the support function -/
noncomputable section

open Set Metric Filter Topology TauCeti
open scoped NNReal RealInnerProductSpace ContDiff

namespace CapillaryLp.DiskSpace

variable {ι : Type} {n : ℕ} {R : ℝ} {α : ℝ≥0} {x y : E n}
    {X Y Z : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] {F H : ι → E n → X} {G : ι → E n → Y}
    {V : E n → E n} {m : ℕ}

variable {d : Orders n}

open Matrix
open scoped Matrix.Norms.Elementwise

variable {A : ι → E n → DualMat n} {U W : ι → E n → ℝ} {k : ℕ}


theorem Uniform.isometry {F : ι → E n → X} (h : Uniform α F (disk n R)) (e : X ≃ₗᵢ[ℝ] Y) :
    Uniform α (fun i x => e (F i x)) (disk n R) := by
  obtain ⟨K,M,hh⟩ := h
  refine ⟨K,M,fun i => ⟨?_,fun x hx => (e.norm_map _).le.trans ((hh i).2 _ hx)⟩⟩
  intro x hx y hy
  rw [e.isometry.edist_eq]
  exact (hh i).1 x hx y hy

theorem Bounded.iterated [FiniteDimensional ℝ X] (h : Bounded R α (orders n R m) F) :
    Uniform α (fun i => iteratedFDeriv ℝ m (F i)) (disk n R) := by
  induction m generalizing X with
  | zero => exact h.uniform.isometry (continuousMultilinearCurryFin0 ℝ (E n) X).symm
  | succ m ih =>
    refine ((ih h.regular).isometry
      (continuousMultilinearCurryRightEquiv' ℝ m (E n) X).symm).congr ?_
    intro i x _
    exact iteratedFDeriv_succ_eq_comp_right.symm

theorem HighInput.support_bound (h : HighInput R k α U) (m : ℕ) :
    Uniform α (fun i => iteratedFDeriv ℝ m (support (U i))) (disk n R) := by
  have hw := invariant (ι:=ι) h.range (n:=n) (f:=fun x => (w x)⁻¹)
    (fun x _ => w_smooth.contDiffAt.inv (w_pos x).ne') (orders n R m)
  exact (Bounded.eq (H:=fun i => support (U i)) ((h.bound m).mul hw)
    (fun _ _ => (div_eq_mul_inv _ _).symm)).iterated


end CapillaryLp.DiskSpace

