import CapillaryLp.MixedMatrix

/-! # The part of the Hessian determined by angular derivatives -/
noncomputable section

open Set Metric Filter Topology TauCeti
open scoped NNReal RealInnerProductSpace ContDiff

namespace CapillaryLp.DiskSpace

variable {n : ℕ} {R : ℝ} {α β : ℝ≥0} {x y : E n}

open Matrix
open scoped Matrix.Norms.Elementwise

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] {m : ℕ} {s : Set (E n)}
  {U : X → Solution n R α} {O : X → End n} {u : E n → ℝ}

variable {b : E n}

def unknown (u : E n → ℝ) (b x : E n) := D2 u x b b / ⟪b,x⟫^2

def residual (u : E n → ℝ) (b x : E n) :=
  Hess u x - unknown u b x • CapillaryLp.outer x x

theorem residual_add (u : E n → ℝ) (b x : E n) :
    residual u b x + unknown u b x • CapillaryLp.outer x x = Hess u x := sub_add_cancel _ _

theorem residual_entry (hu : ContDiffAt ℝ 2 u x) (hb : ⟪b,x⟫ ≠ 0) (i j : Fin n) :
    residual u b x i j =
      D2 u x (e i) (skew b (e j) x) / ⟪b,x⟫ +
      ⟪e j,x⟫ * D2 u x b (skew b (e i) x) / (⟪b,x⟫ * ⟪b,x⟫) := by
  have he (l : Fin n) : ⟪e l,x⟫ = x l := by
    rw [real_inner_comm]; simp [e]
  have hs : D2 u x b (e i) = D2 u x (e i) b := (hu.isSymmSndFDerivAt (by simp)).eq _ _
  simp only [residual,unknown,Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul,CapillaryLp.outer,vecMulVec_apply,
    Hess_apply,skew_apply,map_sub,map_smul,he,hs]
  field_simp
  ring

theorem mixed_residual (hR : 0 < R) (hs : s ⊆ disk n R)
    (ho : SmoothRotations R α u) (h : OrbitFamily u O U)
    (hg : Gradients s m R α u) (hb : ‖b‖ = 1) (hne : ∀ x ∈ s, ⟪b,x⟫ ≠ 0) :
    AllMixed s m (fun t x => residual (lift (U t)) b x) := by
  have hp (c : E n) : AllMixed s m (fun _ : X => fun x => ⟪c,x⟫) :=
    DiskSpace.static (contDiff_const.inner ℝ contDiff_id).contDiffOn
  have ht := mixed_angular hR hs ho h hg hb
  refine mixed_matrix fun i j => ?_
  have h₁ := (ht (e j) (e i)).div (hp b) hne
  have h₂ := ((hp (e j)).mul (ht (e i) b)).div ((hp b).mul (hp b))
    fun x hx => mul_ne_zero (hne x hx) (hne x hx)
  exact (h₁.add h₂).ext fun _ _ hx => residual_entry (lift_c2 hR _ _ (hs hx)) (hne _ hx) i j

end CapillaryLp.DiskSpace

