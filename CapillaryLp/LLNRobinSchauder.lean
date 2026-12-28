import CapillaryLp.LLNRobinPolynomial
import CapillaryLp.UniformSchauder

/-! # The Schauder estimate for S with homogeneous boundary condition

If S₂ u vanishes on the sphere, then the radial derivative of q u there
equals q u, where q is the exponential of a quadratic function. This
reduces the estimate to the reflected Schauder estimate on the disk.
-/
noncomputable section
open Set Metric Filter Topology TauCeti
open scoped NNReal RealInnerProductSpace ContDiff Matrix.Norms.Elementwise

namespace CapillaryLp.DiskSpace.LLN.RobinProblem

variable {ι : Type} {n : ℕ} {R : ℝ} {α : ℝ≥0} {u : E n → ℝ} {x : E n}
    {U : ι → E n → ℝ} {B : ℝ≥0}

def traceL (n : ℕ) : DualMat n := (Matrix.traceLinearMap (Fin n) ℝ ℝ).toContinuousLinearMap

theorem trace_common (n : ℕ) (hR : 0 < R) (α : ℝ≥0) :
    Common R α (fun (_ : ι) (_ : E n) => traceL n) := by
  refine ⟨⟨0,‖traceL n‖₊,fun i =>
    ⟨HolderOnWith.of_dist_le (by simp),fun _ _ => le_rfl⟩⟩,
    ⟨{traceL n},isCompact_singleton,fun _ _ _ => rfl,?_⟩,?_⟩
  · rintro _ rfl b hb
    change 0 < Matrix.trace (CapillaryLp.outer b b)
    rw [CapillaryLp.outer,Matrix.trace_vecMulVec]
    simpa using hb
  · intro _ x hx M
    have hh := mirror_one (show x ≠ 0 from norm_ne_zero_iff.mp (by rw [hx]; exact hR.ne'))
    rw [conjugate_apply,mul_one] at hh
    change Matrix.trace (conjugate (mirror x) M) = Matrix.trace M
    rw [conjugate_apply,Matrix.trace_mul_cycle,mul_eq_one_comm.mp hh,one_mul]

def q (R : ℝ) (x : E n) := Real.exp (((1+R) / R^2) * quad x)

theorem q_smooth (n : ℕ) (R : ℝ) : ContDiff ℝ ∞ (q (n:=n) R) :=
  (contDiff_const.mul (quad_smooth n)).exp

theorem q_nonzero (R : ℝ) (x : E n) : q R x ≠ 0 := (Real.exp_pos _).ne'

theorem q_radial (hR : 0 < R) (hx : ‖x‖ = R) :
    fderiv ℝ (q R) x x = q R x * (1+R) := by
  have hd := cd2_diff (quad_cd2 x)
  unfold q
  rw [fderiv_exp (hd.const_mul _),fderiv_const_mul hd]
  change q R x * (((1+R) / R^2) * fderiv ℝ quad x x) = q R x * (1+R)
  rw [← inner_gradient_left,quad_grad,id_eq,real_inner_self_eq_norm_sq,hx]
  field_simp

theorem q_robin (hR : 0 < R) (hu : C2 R u) (hb : ∀ x, ‖x‖ = R → S₂ R u x = 0) :
    Robin R (fun x => q R x * u x) := by
  intro x hx
  have he := hb x hx
  rw [S₂,outward,map_smul,smul_eq_mul] at he
  field_simp at he
  rw [fderiv_fun_mul ((q_smooth n R).differentiable (by simp) _) (hu.diff (mem_disk.mpr hx.le))]
  change q R x * fderiv ℝ u x x + u x * fderiv ℝ (q R) x x = _
  rw [q_radial hR hx]
  linear_combination q R x * he

theorem lap_product (hf : ContDiffAt ℝ 2 u x) {v : E n → ℝ} (hv : ContDiffAt ℝ 2 v x) :
    S₁ (fun x => u x * v x) x = u x * S₁ v x +
      2 * (∑ i, fderiv ℝ u x (e i) * fderiv ℝ v x (e i)) + S₁ u x * v x := by
  simp only [S₁,lap,D2_mul hf hv,Finset.sum_add_distrib,← Finset.mul_sum,← Finset.sum_mul]
  ring

theorem lap_product_uniform (hr : RangeCondition R α) (hU : ∀ i, C2 R (U i))
    (h₀ : Uniform α U (disk n R)) (h₁ : Uniform α (fun i => fderiv ℝ (U i)) (disk n R))
    (hl : Uniform α (fun i => S₁ (U i)) (disk n R)) :
    Uniform α (fun i => S₁ (fun x => q R x * U i x)) (disk n R) := by
  have hq : UniformRegular R α 2 (fun _ : ι => (q R : E n → ℝ)) :=
    UniformRegular.fixed (regular_smooth hr.high.le (fun _ _ => (q_smooth n R).contDiffAt) 2) hr.low
  have hc : ∀ _ : ι, C2 R (q (n:=n) R) :=
    fun _ _ _ => ((q_smooth n R).of_le (by simp : (2:WithTop ℕ∞) ≤ ∞)).contDiffAt
  have hd := (uniform_D hr hc hq).uniform
  have hs := Uniform.sum Finset.univ fun j : Fin n => (hd.eval (e j)).mul (h₁.eval (e j))
  have hs' := hs.map (P:=fun t => 2 * t) (contDiff_const.mul contDiff_id)
  have he := ((hq.uniform.mul hl).add hs').add ((uniform_S₁ hr hc hq).uniform.mul h₀)
  exact he.congr fun i x hx => (lap_product (hc i _ hx) (hU i _ hx)).symm

theorem regular_two (hc : ∀ i, C2 R (U i)) (h₀ : Uniform α U (disk n R))
    (h₁ : Uniform α (fun i => fderiv ℝ (U i)) (disk n R))
    (h₂ : Uniform α (fun i => D2 (U i)) (disk n R)) :
    UniformRegular R α 2 U :=
  ⟨h₀,_,⟨h₁,_,h₂,fun i _ hx => ((hc i).diffD hx).hasFDerivAt.hasFDerivWithinAt⟩,
    fun i _ hx => ((hc i).diff hx).hasFDerivAt.hasFDerivWithinAt⟩

theorem uniform_two (hn : 0 < n) (hr : RangeCondition R α) (hc : ∀ i, C2 R (U i))
    (hb : ∀ i x, ‖x‖ = R → S₂ R (U i) x = 0) (hB : ∀ i, JetBound R B (U i))
    (hl : Uniform α (fun i => S₁ (U i)) (disk n R)) :
    UniformRegular R α 2 U := by
  have h₀ : Uniform α U (disk n R) :=
    ⟨_,B,fun i => ⟨(hB i).val_holder (hc i) hr.high.le,(hB i).val⟩⟩
  have h₁ : Uniform α (fun i => fderiv ℝ (U i)) (disk n R) :=
    ⟨_,B,fun i => ⟨(hB i).first_holder (hc i) hr.high.le,(hB i).first⟩⟩
  have hU : UniformRegular R α 1 U :=
    ⟨h₀,_,h₁,fun i _ hx => ((hc i).diff hx).hasFDerivAt.hasFDerivWithinAt⟩
  let V (i : ι) (x : E n) := q R x * U i x
  have hq : Smooth R (q (n:=n) R) := fun _ _ => (q_smooth n R).contDiffAt
  have hq' := UniformRegular.fixed (ι:=ι) (regular_smooth hr.high.le hq 1) hr.low
  have hv : UniformRegular R α 1 V :=
    (hq'.prod hU).post (P:=fun p => p.1 * p.2) (contDiff_fst.mul contDiff_snd)
  have hv₀ := hv.uniform
  have hvc : ∀ i, C2 R (V i) := fun i x hx =>
    ((hq x hx).of_le (by simp)).mul (hc i x hx)
  have hv₁ := (uniform_D hr hvc hv).uniform
  have hv₂ := (trace_common n (ι:=ι) hr.pos α).schauder hn hr.pos hr.low hr.high hvc
    (fun i => q_robin hr.pos (hc i) (hb i)) hv₀ hv₁ (lap_product_uniform hr hc h₀ h₁ hl)
  have hV := regular_two hvc hv₀ hv₁ hv₂
  have hi : Smooth R (fun x : E n => (q R x)⁻¹) :=
    fun x hx => (hq x hx).inv (q_nonzero R x)
  have hi' := UniformRegular.fixed (ι:=ι) (regular_smooth hr.high.le hi 2) hr.low
  exact ((hi'.prod hV).post (P:=fun p => p.1 * p.2) (contDiff_fst.mul contDiff_snd)).congr
    fun i x _ => inv_mul_cancel_left₀ (q_nonzero R x) (U i x)

end CapillaryLp.DiskSpace.LLN.RobinProblem
