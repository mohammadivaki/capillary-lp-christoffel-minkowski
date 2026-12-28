import CapillaryLp.PolynomialAlgebra

/-! # The Euler operator on even polynomials -/
noncomputable section

open Set Metric Filter Topology
open scoped RealInnerProductSpace ContDiff

namespace CapillaryLp

variable {n : ℕ} {R : ℝ} {u v : E n → ℝ} {x y : E n}

namespace PolynomialData

variable {m d j : ℕ} {a b : E n}

theorem even_diff (hu : u ∈ evenPoly n m) (x : E n) : DifferentiableAt ℝ u x :=
  (even_smooth hu).differentiable (by simp) _

theorem even_cd2 (hu : u ∈ evenPoly n m) (x : E n) : ContDiffAt ℝ 2 u x :=
  ((even_smooth hu).of_le (by simp : (2:WithTop ℕ∞) ≤ ∞)).contDiffAt

theorem height_hom (hu : u ∈ hom n d) : height u = (1 - (d:ℝ)) • u := by
  funext x
  rw [height,euler hu,Pi.smul_apply,smul_eq_mul]
  ring

theorem height_add (hu : u ∈ evenPoly n m) (hv : v ∈ evenPoly n m) :
    height (u+v) = height u + height v := by
  funext x
  simp [height,fderiv_add (even_diff hu x) (even_diff hv x)]
  ring

theorem height_smul (hu : u ∈ evenPoly n m) (c : ℝ) :
    height (c • u) = c • height u := by
  funext x
  simp [height,fderiv_const_smul (even_diff hu x)]
  ring

theorem height_zero (n : ℕ) : height (0 : E n → ℝ) = 0 := by
  funext x
  simp [height]

theorem height_mem (hu : u ∈ evenPoly n m) : height u ∈ evenPoly n m := by
  suffices u ∈ evenPoly n m ∧ height u ∈ evenPoly n m from this.2
  apply even_ind (P := fun f => f ∈ evenPoly n m ∧ height f ∈ evenPoly n m) hu
  · intro j hj f hf
    rw [height_hom hf]
    exact ⟨hom_evenPoly hf hj,Submodule.smul_mem _ _ (hom_evenPoly hf hj)⟩
  · rw [height_zero]
    exact ⟨Submodule.zero_mem _,Submodule.zero_mem _⟩
  · rintro f g ⟨h,h'⟩ ⟨l,l'⟩
    rw [height_add h l]
    exact ⟨Submodule.add_mem _ h l,Submodule.add_mem _ h' l'⟩

def eulerMap (n m : ℕ) : evenPoly n m →ₗ[ℝ] evenPoly n m where
  toFun f := ⟨height f.val,height_mem f.property⟩
  map_add' f g := Subtype.ext (height_add f.property g.property)
  map_smul' c f := Subtype.ext (height_smul f.property c)

theorem euler_surj (n m : ℕ) : Function.Surjective (eulerMap n m) := by
  intro u
  suffices ∃ v ∈ evenPoly n m, height v = u.val by
    obtain ⟨v,hv,he⟩ := this
    exact ⟨⟨v,hv⟩,Subtype.ext he⟩
  apply even_ind (P := fun f => ∃ v ∈ evenPoly n m, height v = f) u.property
  · intro j hj f hf
    let a : ℝ := 1 - ((2*j:ℕ):ℝ)
    have ha : a ≠ 0 := by
      apply sub_ne_zero.mpr
      exact_mod_cast (show 1 ≠ 2*j by omega)
    have h := hom_evenPoly hf hj
    refine ⟨a⁻¹ • f,Submodule.smul_mem _ _ h,?_⟩
    rw [height_smul h,height_hom hf]
    exact inv_smul_smul₀ ha f
  · exact ⟨0,Submodule.zero_mem _,height_zero _⟩
  · rintro f g ⟨u,hu,rfl⟩ ⟨v,hv,rfl⟩
    exact ⟨u+v,Submodule.add_mem _ hu hv,height_add hu hv⟩

def eulerEquiv (n m : ℕ) : evenPoly n m ≃ₗ[ℝ] evenPoly n m :=
  LinearEquiv.ofBijective (eulerMap n m)
    ⟨LinearMap.injective_iff_surjective.mpr (euler_surj n m),euler_surj n m⟩

end PolynomialData


end CapillaryLp

