import CapillaryLp.Homogeneous

/-! # Finite-dimensional spaces of polynomial data -/
noncomputable section

open Set Metric Filter Topology
open scoped RealInnerProductSpace ContDiff

namespace CapillaryLp

variable {n : ℕ} {R : ℝ} {u v : E n → ℝ} {x y : E n}

namespace PolynomialData

variable {m d j : ℕ} {a b : E n}

def homGrad (n d : ℕ) : hom n (d+1) →ₗ[ℝ] (Fin n → hom n d) where
  toFun u i := ⟨partialD (e i) u.val,hom_partial u.property _⟩
  map_add' u v := by
    funext i
    apply Subtype.ext
    funext x
    change fderiv ℝ (u.val+v.val) x (e i) = _
    rw [fderiv_add (hom_diff u.property x) (hom_diff v.property x)]
    rfl
  map_smul' t u := by
    funext i
    apply Subtype.ext
    funext x
    change fderiv ℝ (t • u.val) x (e i) = _
    rw [fderiv_const_smul (hom_diff u.property x)]
    rfl

theorem homGrad_inj (n d : ℕ) : Function.Injective (homGrad n d) := by
  intro u v he
  apply Subtype.ext
  funext x
  have hd : fderiv ℝ u.val x = fderiv ℝ v.val x := by
    apply ContinuousLinearMap.coe_injective
    apply (EuclideanSpace.basisFun (Fin n) ℝ).toBasis.ext
    intro i
    simp only [OrthonormalBasis.coe_toBasis,EuclideanSpace.basisFun_apply]
    exact congrFun (congrArg Subtype.val (congrFun he i)) x
  have hi := congrArg (fun L : E n →L[ℝ] ℝ => L x) hd
  rw [euler u.property,euler v.property] at hi
  exact mul_left_cancel₀ (by positivity) hi

instance hom_finite (n d : ℕ) : FiniteDimensional ℝ (hom n d) := by
  induction d with
  | zero =>
    let L : hom n 0 →ₗ[ℝ] ℝ := (LinearMap.proj 0).comp (hom n 0).subtype
    apply FiniteDimensional.of_injective L
    intro u v he
    apply Subtype.ext
    rw [hom_const u.property,hom_const v.property]
    exact funext fun _ => he
  | succ d ih =>
    exact FiniteDimensional.of_injective _ (homGrad_inj n d)

def poly (n m : ℕ) : Submodule ℝ (E n → ℝ) :=
  ⨆ j : Fin (m+1), hom n j.val

def evenPoly (n m : ℕ) : Submodule ℝ (E n → ℝ) :=
  ⨆ j : Fin (m+1), hom n (2*j.val)

instance poly_finite (n m : ℕ) : FiniteDimensional ℝ (poly n m) := by
  unfold poly
  infer_instance

instance evenPoly_finite (n m : ℕ) : FiniteDimensional ℝ (evenPoly n m) := by
  unfold evenPoly
  infer_instance

theorem hom_poly (hu : u ∈ hom n d) (h : d ≤ m) : u ∈ poly n m :=
  Submodule.mem_iSup_of_mem (⟨d,by omega⟩ : Fin (m+1)) hu

theorem hom_evenPoly (hu : u ∈ hom n (2*d)) (h : d ≤ m) : u ∈ evenPoly n m :=
  Submodule.mem_iSup_of_mem (⟨d,by omega⟩ : Fin (m+1)) hu

theorem poly_ind {P : (E n → ℝ) → Prop} (hu : u ∈ poly n m)
    (h : ∀ d ≤ m, ∀ v ∈ hom n d, P v) (hz : P 0)
    (ha : ∀ u v, P u → P v → P (u+v)) : P u :=
  Submodule.iSup_induction _ (motive := P) hu (fun i => h i.val (by omega)) hz ha

theorem even_ind {P : (E n → ℝ) → Prop} (hu : u ∈ evenPoly n m)
    (h : ∀ d ≤ m, ∀ v ∈ hom n (2*d), P v) (hz : P 0)
    (ha : ∀ u v, P u → P v → P (u+v)) : P u :=
  Submodule.iSup_induction _ (motive := P) hu (fun i => h i.val (by omega)) hz ha

theorem even_poly (hu : u ∈ evenPoly n m) : u ∈ poly n (2*m) :=
  even_ind hu (fun _ hd _ hv => hom_poly hv (by omega))
    (Submodule.zero_mem _) (fun _ _ => Submodule.add_mem _)

theorem poly_mono (h : m ≤ j) : poly n m ≤ poly n j :=
  fun _ hu => poly_ind hu (fun _ hd _ hv => hom_poly hv (hd.trans h))
    (Submodule.zero_mem _) (fun _ _ => Submodule.add_mem _)

theorem poly_smooth (hu : u ∈ poly n m) : ContDiff ℝ ∞ u :=
  poly_ind hu (fun _ _ _ hv => hom_smooth hv)
    contDiff_const (fun _ _ h₁ h₂ => h₁.add h₂)

theorem even_smooth (hu : u ∈ evenPoly n m) : ContDiff ℝ ∞ u :=
  poly_smooth (even_poly hu)

theorem even_reflect (hu : u ∈ evenPoly n m) (x : E n) : u (-x) = u x := by
  apply even_ind (P := fun f => f (-x) = f x) hu
  · intro j _ f hf
    simpa [pow_mul] using hom_scale hf (-1) x
  · rfl
  · intro f g hf hg
    rw [Pi.add_apply,Pi.add_apply,hf,hg]

end PolynomialData


end CapillaryLp

