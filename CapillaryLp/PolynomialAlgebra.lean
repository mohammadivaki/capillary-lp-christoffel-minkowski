import CapillaryLp.PolynomialSpace
import Mathlib.Analysis.Analytic.Uniqueness

/-! # Multiplication, reflection and uniqueness of polynomials -/
noncomputable section

open Set Metric Filter Topology
open scoped RealInnerProductSpace ContDiff

namespace CapillaryLp

variable {n : ℕ} {R : ℝ} {u v : E n → ℝ} {x y : E n}

namespace PolynomialData

variable {m d j : ℕ} {a b : E n}

theorem poly_const (m : ℕ) (c : ℝ) : (fun _ => c) ∈ poly n m :=
  hom_poly (d := 0) ⟨contDiff_const,by simp⟩ (Nat.zero_le _)

theorem poly_mul (hu : u ∈ poly n m) (hv : v ∈ poly n d) : u*v ∈ poly n (m+d) := by
  apply poly_ind (P := fun f => f*v ∈ poly n (m+d)) hu
  · intro j hj f hf
    apply poly_ind (P := fun g => f*g ∈ poly n (m+d)) hv
    · exact fun i hi _ hg => hom_poly (hom_mul hf hg) (by omega)
    · rw [mul_zero]; exact Submodule.zero_mem _
    · intro a b ha hb
      rw [mul_add]
      exact Submodule.add_mem _ ha hb
  · rw [zero_mul]; exact Submodule.zero_mem _
  · intro a b ha hb
    rw [add_mul]
    exact Submodule.add_mem _ ha hb

theorem poly_pow (hu : u ∈ poly n m) (j : ℕ) : u^j ∈ poly n (m*j) := by
  induction j with
  | zero =>
    rw [pow_zero]
    exact poly_const _ 1
  | succ j ih =>
    rw [pow_succ,Nat.mul_succ]
    exact poly_mul ih hu

def reflect (u : E n → ℝ) (x : E n) := u (-x)

theorem poly_even_part (hu : u ∈ poly n m) : u + reflect u ∈ evenPoly n m := by
  apply poly_ind (P := fun f => f + reflect f ∈ evenPoly n m) hu
  · intro d hd f hf
    have he : reflect f = ((-1:ℝ)^d) • f := by
      funext x
      simpa [reflect] using hom_scale hf (-1) x
    rw [he]
    rcases Nat.even_or_odd d with ⟨j,hj⟩|h
    · have h : f ∈ hom n (2*j) := by rwa [two_mul,← hj]
      exact hom_evenPoly ((hom _ _).add_mem h ((hom _ _).smul_mem _ h)) (by omega)
    · rw [h.neg_one_pow,neg_one_smul,add_neg_cancel]
      exact Submodule.zero_mem _
  · rw [zero_add,show reflect (0:E n → ℝ) = 0 from rfl]
    exact Submodule.zero_mem _
  · intro f g hf hg
    rw [show reflect (f+g) = reflect f + reflect g from rfl,add_add_add_comm]
    exact Submodule.add_mem _ hf hg

theorem analytic_ray (hu : u ∈ poly n m) (x : E n) :
    AnalyticOnNhd ℝ (fun t : ℝ => u (t • x)) univ := by
  apply poly_ind (P := fun f => AnalyticOnNhd ℝ (fun t : ℝ => f (t • x)) univ) hu
  · intro d _ f hf
    simp_rw [hom_scale hf]
    exact (analyticOnNhd_id.pow _).mul analyticOnNhd_const
  · exact analyticOnNhd_const
  · exact fun _ _ hf hg => hf.add hg

theorem poly_zero (hu : u ∈ poly n m) (hR : 0 < R)
    (he : ∀ x : E n, ‖x‖ < R → u x = 0) : u = 0 := by
  funext x
  have hc : ContinuousAt (fun t : ℝ => ‖t • x‖) 0 :=
    (continuousAt_id.smul continuousAt_const).norm
  have hz : (fun t : ℝ => u (t • x)) =ᶠ[𝓝 0] fun _ => 0 :=
    (hc.eventually (gt_mem_nhds (by simpa using hR))).mono fun _ ht => he _ ht
  simpa using congrFun ((analytic_ray hu x).eq_of_eventuallyEq analyticOnNhd_const hz) 1

end PolynomialData


end CapillaryLp

