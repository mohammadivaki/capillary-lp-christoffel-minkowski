import CapillaryLp.PolynomialHess
import CapillaryLp.RobinPolynomial
import CapillaryLp.ZeroKernel

/-! # The constant coefficient Robin problem with even polynomial data -/
noncomputable section

open Set Metric Filter Topology
open scoped RealInnerProductSpace ContDiff

namespace CapillaryLp

variable {n : ℕ} {R : ℝ} {u v : E n → ℝ} {x y : E n}

namespace PolynomialData

variable {m d j : ℕ} {a b : E n}

open Matrix
open scoped Matrix.Norms.Elementwise

variable {k : ℕ}

def baseForm (n k : ℕ) : Mat n →L[ℝ] ℝ := slot k 1 1

theorem base_kernel (hn : 2 ≤ n) (hk : 1 ≤ k) (hR : 0 < R)
    (hu : C2 R u) (hr : Robin R u) (he : EvenOn R u)
    (hz : ∀ x ∈ disk n R, baseForm n k (Hess u x) = 0) : EqOn u 0 (disk n R) := by
  refine linear_kernel_zero hR hn hk (parabola_cap n R) (parabola_cap n R)
    (parabola_pos n hR) (parabola_pos n hR) hu hr he ?_
  intro x hx
  rw [mixedVariation,parabola_Hess]
  exact hz _ hx

def equationL (n k m : ℕ) (R : ℝ) : evenPoly n m →ₗ[ℝ] evenPoly n m :=
  (applyHess m (baseForm n k)).comp (solveHeight n m R)

theorem equationL_inj (hn : 2 ≤ n) (hk : 1 ≤ k) (hR : 0 < R) (m : ℕ) :
    Function.Injective (equationL n k m R) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro f hf
  let v := (solveHeight n m R f).val
  have hv : v ∈ evenPoly n (m+1) := (solveHeight n m R f).property
  have hc : C2 R v := fun _ _ => even_cd2 hv _
  have he : EqOn v 0 (disk n R) := base_kernel hn hk hR hc (solveHeight_robin R f)
    (fun x _ => even_reflect hv x) (fun x _ => congrFun (congrArg Subtype.val hf) x)
  apply Subtype.ext
  apply poly_zero (even_poly f.property) hR
  intro x hx
  have hm := mem_disk.mpr hx.le
  have hd : fderiv ℝ v x = 0 :=
    (disk_deriv_eq (g := fun _ => 0) hR hm (hc.diff hm) (differentiableAt_const _) he).trans
      (by simp)
  have ht : height v x = 0 := by rw [height,hd,he hm]; simp
  have heq : height v x = weight R x * f.val x := congrFun (solveHeight_eq R f) x
  rw [ht,weight_eq] at heq
  exact (mul_eq_zero.mp heq.symm).resolve_left (by nlinarith [norm_nonneg x])

theorem polynomial_solution (hn : 2 ≤ n) (hk : 1 ≤ k) (hR : 0 < R)
    (hu : u ∈ evenPoly n m) :
    ∃ v ∈ evenPoly n (m+1), Robin R v ∧ ∀ x : E n, baseForm n k (Hess v x) = u x := by
  have hs := LinearMap.injective_iff_surjective.mp (equationL_inj hn hk hR m)
  obtain ⟨f,hf⟩ := hs ⟨u,hu⟩
  exact ⟨_,(solveHeight n m R f).property,solveHeight_robin R f,
    fun x => congrFun (congrArg Subtype.val hf) x⟩

end PolynomialData


end CapillaryLp

