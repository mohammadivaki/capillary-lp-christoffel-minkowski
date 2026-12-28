import CapillaryLp.EulerMap
import CapillaryLp.Higher

/-! # The constant coefficient operator on polynomial data -/
noncomputable section

open Set Metric Filter Topology
open scoped RealInnerProductSpace ContDiff

namespace CapillaryLp

variable {n : ℕ} {R : ℝ} {u v : E n → ℝ} {x y : E n}

namespace PolynomialData

variable {m d j : ℕ} {a b : E n}

open Matrix
open scoped Matrix.Norms.Elementwise

theorem hom_Hess_scale (hu : u ∈ hom n (d+2)) (t : ℝ) (x : E n) :
    Hess u (t • x) = t^d • Hess u x := by
  ext i j
  have he (y : E n) : partialD (e i) (partialD (e j) u) y = Hess u y i j := by
    have hc : ContDiff ℝ ∞ (fderiv ℝ u) := (hom_smooth hu).fderiv_right (by simp)
    exact D_linear (ContinuousLinearMap.apply ℝ ℝ (e j)) (hc.differentiable (by simp) y) (e i)
  rw [Matrix.smul_apply,smul_eq_mul,← he,← he]
  exact hom_scale (hom_partial (hom_partial hu _) _) t x

theorem hom_Hess (hu : u ∈ hom n (d+2)) (L : Mat n →L[ℝ] ℝ) :
    (fun x => L (Hess u x)) ∈ hom n d := by
  have hc : ContDiff ℝ ∞ (fderiv ℝ u) := (hom_smooth hu).fderiv_right (by simp)
  have hc' : ContDiff ℝ ∞ (D2 u) := hc.fderiv_right (by simp)
  refine ⟨L.contDiff.comp ((matOf n).contDiff.comp hc'),?_⟩
  intro t x
  dsimp only
  rw [hom_Hess_scale hu,map_smul,smul_eq_mul]

theorem even_Hess (hu : u ∈ evenPoly n (m+1)) (L : Mat n →L[ℝ] ℝ) :
    (fun x => L (Hess u x)) ∈ evenPoly n m := by
  suffices u ∈ evenPoly n (m+1) ∧ (fun x => L (Hess u x)) ∈ evenPoly n m from this.2
  have hz (c : ℝ) : (fun x => L (Hess (fun _ => c) x)) ∈ evenPoly n m := by
    have he (x : E n) : Hess (fun _ => c) x = 0 := by ext; simp
    simp only [he,map_zero]
    exact (evenPoly n m).zero_mem
  apply even_ind (P := fun f => f ∈ evenPoly n (m+1) ∧
    (fun x => L (Hess f x)) ∈ evenPoly n m) hu
  · intro j hj f hf
    refine ⟨hom_evenPoly hf hj,?_⟩
    cases j with
    | zero =>
      rw [hom_const hf]
      exact hz _
    | succ i =>
      rw [Nat.mul_succ] at hf
      exact hom_evenPoly (hom_Hess hf L) (by omega)
  · exact ⟨Submodule.zero_mem _,hz 0⟩
  · rintro f g ⟨hf,hf'⟩ ⟨hg,hg'⟩
    refine ⟨Submodule.add_mem _ hf hg,?_⟩
    have he : (fun x => L (Hess (f+g) x)) =
        (fun x => L (Hess f x)) + (fun x => L (Hess g x)) := by
      funext x
      rw [Pi.add_apply,Hess_add (even_cd2 hf x) (even_cd2 hg x),map_add]
    rw [he]
    exact Submodule.add_mem _ hf' hg'

def applyHess (m : ℕ) (L : Mat n →L[ℝ] ℝ) : evenPoly n (m+1) →ₗ[ℝ] evenPoly n m where
  toFun f := ⟨fun x => L (Hess f.val x),even_Hess f.property L⟩
  map_add' f g := by
    apply Subtype.ext
    funext x
    change L (Hess (f.val + g.val) x) = L (Hess f.val x) + L (Hess g.val x)
    rw [Hess_add (even_cd2 f.property x) (even_cd2 g.property x),map_add]
  map_smul' t f := by
    apply Subtype.ext
    funext x
    change L (Hess (t • f.val) x) = t • L (Hess f.val x)
    rw [Hess_smul (even_cd2 f.property x),map_smul]

end PolynomialData


end CapillaryLp

