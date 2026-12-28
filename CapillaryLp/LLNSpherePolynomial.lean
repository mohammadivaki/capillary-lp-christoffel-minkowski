import CapillaryLp.LLNFormulaMaximum
import CapillaryLp.LLNFormulaBounds
import CapillaryLp.Approximation

/-! # The shifted spherical Laplacian on polynomial data -/

noncomputable section

open Set Metric Filter Topology
open scoped NNReal RealInnerProductSpace ContDiff Matrix.Norms.Elementwise

namespace CapillaryLp.DiskSpace.LLN

variable {n : ℕ} {R N : ℝ} {u v y h : E n → ℝ} {x a : E n}
    {A : E n → DualMat n} {β : E n → E n}

open PolynomialData
variable {d m : ℕ} {f g : E n → ℝ} {α : ℝ≥0}

def sphericalFactor (n d : ℕ) (R : ℝ) :=
  1 + (d:ℝ) * ((d:ℝ) + n - 2) / R^2

theorem sphericalFactor_pos (hn : 2 ≤ n) (R : ℝ) (d : ℕ) :
    0 < sphericalFactor n d R := by
  have hn' : 2 ≤ (n:ℝ) := by exact_mod_cast hn
  have hd : 0 ≤ (d:ℝ) + n - 2 := by linarith
  exact add_pos_of_pos_of_nonneg one_pos (div_nonneg (mul_nonneg (Nat.cast_nonneg _) hd)
    (sq_nonneg _))

theorem hom_second (hf : f ∈ hom n d) (x : E n) :
    D2 f x x x = (d:ℝ) * ((d:ℝ) - 1) * f x := by
  have he : euler f = (d:ℝ) • f := funext (PolynomialData.euler hf)
  have hc : ContDiffAt ℝ 2 f x := (hom_smooth hf).contDiffAt.of_le (by simp)
  have hh := D_euler hc x
  rw [he,fderiv_const_smul (hom_diff hf x)] at hh
  change (d:ℝ) * fderiv ℝ f x x = fderiv ℝ f x x + D2 f x x x at hh
  rw [PolynomialData.euler hf] at hh
  linarith only [hh]

theorem T_hom (hR : 0 < R) (hf : f ∈ hom n d) (x : E n) :
    T R f x = lap f x - sphericalFactor n d R * f x := by
  simp [T,tangentialLap,outward,hom_second hf,PolynomialData.euler hf,sphericalFactor]
  field_simp
  ring

theorem lap_hom (hf : f ∈ hom n (d+2)) : lap f ∈ hom n d := by
  have hc : ContDiff ℝ ∞ (fderiv ℝ f) := (hom_smooth hf).fderiv_right (by simp)
  have hd : ContDiff ℝ ∞ (D2 f) := hc.fderiv_right (by simp)
  refine ⟨(traceForm n).contDiff.comp hd,?_⟩
  intro t x
  simp only [lap,Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ =>
    congrArg (fun M : Mat n => M i i) (hom_Hess_scale hf t x)

theorem lap_zero_hom (hf : f ∈ hom n 0) : lap f = 0 := by
  rw [hom_const hf]
  funext x
  simp [lap,D2]

theorem lap_linear_hom (hf : f ∈ hom n 1) : lap f = 0 := by
  funext x
  refine Finset.sum_eq_zero fun i _ => ?_
  have hi := hom_const (hom_partial (d:=0) hf (e i))
  have hc : ContDiffAt ℝ 2 f x := (hom_smooth hf).contDiffAt.of_le (by simp)
  change directional (e i) f = _ at hi
  rw [← D_directional hc,hi]
  simp

theorem T_hom_solve (hn : 2 ≤ n) (hR : 0 < R) (hf : f ∈ hom n d) :
    ∃ u ∈ poly n d, T R u = f := by
  induction d using Nat.strong_induction_on generalizing f with
  | ind d ih =>
    have hp : ∃ v ∈ poly n d, T R v = lap f := by
      match d with
      | 0 =>
        refine ⟨0,Submodule.zero_mem _,?_⟩
        rw [lap_zero_hom hf]
        funext x
        simp [T,tangentialLap,lap,D2]
      | 1 =>
        refine ⟨0,Submodule.zero_mem _,?_⟩
        rw [lap_linear_hom hf]
        funext x
        simp [T,tangentialLap,lap,D2]
      | j+2 =>
        obtain ⟨v,hv,he⟩ := ih j (by omega) (lap_hom hf)
        exact ⟨v,poly_mono (by omega) hv,he⟩
    obtain ⟨v,hv,he⟩ := hp
    let c₀ := sphericalFactor n d R
    have hl : c₀ ≠ 0 := (sphericalFactor_pos hn R d).ne'
    refine ⟨c₀⁻¹ • (v-f),Submodule.smul_mem _ _
      (Submodule.sub_mem _ hv (hom_poly hf le_rfl)),?_⟩
    funext x
    have hu : ContDiffAt ℝ 2 v x := (poly_smooth hv).contDiffAt.of_le (by simp)
    have hg : ContDiffAt ℝ 2 f x := (hom_smooth hf).contDiffAt.of_le (by simp)
    have hh : T R (c₀⁻¹ • (v-f)) x = c₀⁻¹ * (T R v x - T R f x) := by
      rw [T,T,T,tangentialLap_smul R (show ContDiffAt ℝ 2 (v-f) x from hu.sub hg),
        tangentialLap_sub_at R hu hg,Pi.smul_apply,Pi.sub_apply,smul_eq_mul]
      ring
    rw [hh,he,T_hom hR hf,sub_sub_cancel,inv_mul_cancel_left₀ hl]

theorem T_poly_solve (hn : 2 ≤ n) (hR : 0 < R) (hf : f ∈ poly n m) :
    ∃ u ∈ poly n m, T R u = f := by
  apply poly_ind (P:=fun g => ∃ u ∈ poly n m, T R u = g) hf
  · intro j hj g hg
    obtain ⟨u,hu,he⟩ := T_hom_solve hn hR hg
    exact ⟨u,poly_mono hj hu,he⟩
  · refine ⟨0,Submodule.zero_mem _,?_⟩
    funext x
    simp [T,tangentialLap,lap,D2]
  · rintro f g ⟨u,hu,rfl⟩ ⟨v,hv,rfl⟩
    refine ⟨u+v,Submodule.add_mem _ hu hv,?_⟩
    funext x
    have hc : ContDiffAt ℝ 2 u x := (poly_smooth hu).contDiffAt.of_le (by simp)
    have hd : ContDiffAt ℝ 2 v x := (poly_smooth hv).contDiffAt.of_le (by simp)
    have he := tangentialLap_linear hc hd R 1
    rw [one_smul,one_mul] at he
    rw [Pi.add_apply,T,T,T,he,Pi.add_apply]
    ring

theorem T_solve_polynomial (hn : 2 ≤ n) (hr : RangeCondition R α) (hf : f ∈ poly n m) :
    ∃ u, Regular R α 3 u ∧ C3 R u ∧ ∀ z, ‖z‖ = R → T R u z = f z := by
  obtain ⟨u,hu,he⟩ := T_poly_solve hn hr.pos hf
  exact ⟨u,regular_smooth hr.high.le (fun _ _ => (poly_smooth hu).contDiffAt) _,
    fun _ _ => (poly_smooth hu).contDiffAt.of_le (by simp),fun _ _ => congrFun he _⟩

end CapillaryLp.DiskSpace.LLN
