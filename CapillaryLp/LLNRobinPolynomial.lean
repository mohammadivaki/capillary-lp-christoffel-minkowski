import CapillaryLp.Approximation
import CapillaryLp.LLNFormulaMaximum
import CapillaryLp.LLNFormulaBounds

/-! # The polynomial Robin problem for the Laplacian

On a homogeneous polynomial of degree j the operator S₂ acts by the
positive scalar 1 + j/R. We apply its inverse to multiples of the
defining polynomial of the sphere and then use uniqueness for S.
-/
noncomputable section
open Set Metric Filter Topology TauCeti
open scoped NNReal RealInnerProductSpace ContDiff Matrix.Norms.Elementwise

namespace CapillaryLp.DiskSpace.LLN.RobinProblem

open PolynomialData
variable {n m : ℕ} {R : ℝ} {α : ℝ≥0} {u v f : E n → ℝ}

theorem poly_c2 (hu : u ∈ poly n m) (x : E n) : ContDiffAt ℝ 2 u x :=
  ((poly_smooth hu).of_le (by simp : (2:WithTop ℕ∞) ≤ ∞)).contDiffAt

theorem partial_poly (hu : u ∈ poly n (m+1)) (a : E n) :
    partialD a u ∈ poly n m := by
  suffices u ∈ poly n (m+1) ∧ partialD a u ∈ poly n m from this.2
  apply poly_ind (P:=fun f => f ∈ poly n (m+1) ∧ partialD a f ∈ poly n m) hu
  · intro j hj v hv
    refine ⟨hom_poly hv hj,?_⟩
    cases j with
    | zero =>
      rw [hom_const hv,show partialD a (fun _ => v 0) = 0 by ext; simp [partialD]]
      exact Submodule.zero_mem _
    | succ i => exact hom_poly (hom_partial hv _) (by omega)
  · exact ⟨Submodule.zero_mem _,by
      rw [show partialD a 0 = 0 by ext; simp [partialD]]
      exact Submodule.zero_mem _⟩
  · rintro f g ⟨hf,hf'⟩ ⟨hg,hg'⟩
    have he : partialD a (f+g) = partialD a f + partialD a g := by
      funext x
      simp [partialD,fderiv_add (cd2_diff (poly_c2 hf x)) (cd2_diff (poly_c2 hg x))]
    rw [he]
    exact ⟨Submodule.add_mem _ hf hg, Submodule.add_mem _ hf' hg'⟩

theorem lap_poly (hu : u ∈ poly n (m+2)) : S₁ u ∈ poly n m := by
  have he : S₁ u = ∑ i : Fin n, partialD (e i) (partialD (e i) u) := by
    funext x
    rw [S₁,lap,Finset.sum_apply]
    exact Finset.sum_congr rfl fun i _ =>
      (D_linear (ContinuousLinearMap.apply ℝ ℝ (e i)) (cd2_diffD (poly_c2 hu x)) (e i)).symm
  rw [he]
  exact (poly n m).sum_mem fun i _ => partial_poly (partial_poly hu _) _

def lapMap (n m : ℕ) : poly n (m+2) →ₗ[ℝ] poly n m where
  toFun u := ⟨S₁ u.val, lap_poly u.property⟩
  map_add' u v := by
    apply Subtype.ext
    funext x
    change lap (u.val + v.val) x = lap u.val x + lap v.val x
    simpa using lap_linear_comb (poly_c2 u.property x) (poly_c2 v.property x) 1
  map_smul' t u := by
    apply Subtype.ext
    funext x
    change lap (t • u.val) x = t * lap u.val x
    simp [lap,D2_smul (poly_c2 u.property x),Finset.mul_sum]

theorem S₂_hom {j : ℕ} (R : ℝ) (hu : u ∈ hom n j) :
    S₂ R u = (R⁻¹ * (j:ℝ) + 1) • u := by
  funext x
  rw [S₂,outward,map_smul,PolynomialData.euler hu,Pi.smul_apply,smul_eq_mul,smul_eq_mul]
  ring

theorem S₂_add (R : ℝ) (hu : u ∈ poly n m) (hv : v ∈ poly n m) :
    S₂ R (u+v) = S₂ R u + S₂ R v := by
  funext x
  simp [S₂,fderiv_add (cd2_diff (poly_c2 hu x)) (cd2_diff (poly_c2 hv x))]
  ring

theorem S₂_scale (R : ℝ) (hu : u ∈ poly n m) (c : ℝ) : S₂ R (c • u) = c • S₂ R u := by
  funext x
  simp [S₂,fderiv_const_smul (cd2_diff (poly_c2 hu x)),mul_add]

theorem S₂_zero (n : ℕ) (R : ℝ) : S₂ R (0 : E n → ℝ) = 0 := by
  funext x
  simp [S₂]

theorem S₂_poly (R : ℝ) (hu : u ∈ poly n m) : S₂ R u ∈ poly n m := by
  suffices u ∈ poly n m ∧ S₂ R u ∈ poly n m from this.2
  apply poly_ind (P:=fun v => v ∈ poly n m ∧ S₂ R v ∈ poly n m) hu
  · intro j hj v hv
    rw [S₂_hom R hv]
    exact ⟨hom_poly hv hj,Submodule.smul_mem _ _ (hom_poly hv hj)⟩
  · rw [S₂_zero]
    exact ⟨Submodule.zero_mem _,Submodule.zero_mem _⟩
  · rintro f g ⟨hf,hf'⟩ ⟨hg,hg'⟩
    rw [S₂_add R hf hg]
    exact ⟨Submodule.add_mem _ hf hg,Submodule.add_mem _ hf' hg'⟩

def boundaryMap (n m : ℕ) (R : ℝ) : poly n m →ₗ[ℝ] poly n m where
  toFun u := ⟨S₂ R u.val,S₂_poly R u.property⟩
  map_add' u v := Subtype.ext (S₂_add R u.property v.property)
  map_smul' t u := Subtype.ext (S₂_scale R u.property t)

theorem boundary_surj (n m : ℕ) (hR : 0 < R) : Function.Surjective (boundaryMap n m R) := by
  intro u
  suffices ∃ v ∈ poly n m, S₂ R v = u.val by
    obtain ⟨v,hv,he⟩ := this
    exact ⟨⟨v,hv⟩,Subtype.ext he⟩
  apply poly_ind (P:=fun f => ∃ v ∈ poly n m, S₂ R v = f) u.property
  · intro j hj f hf
    let a := R⁻¹ * (j:ℝ) + 1
    have ha : a ≠ 0 := by unfold a; positivity
    have h := hom_poly hf hj
    refine ⟨a⁻¹ • f,Submodule.smul_mem _ _ h,?_⟩
    rw [S₂_scale R h,S₂_hom R hf]
    exact inv_smul_smul₀ ha f
  · exact ⟨0,Submodule.zero_mem _,S₂_zero n R⟩
  · rintro f g ⟨u,hu,rfl⟩ ⟨v,hv,rfl⟩
    exact ⟨u+v, Submodule.add_mem _ hu hv,S₂_add R hu hv⟩

def boundaryEquiv (n m : ℕ) (hR : 0 < R) : poly n m ≃ₗ[ℝ] poly n m :=
  LinearEquiv.ofBijective (boundaryMap n m R)
    ⟨LinearMap.injective_iff_surjective.mpr (boundary_surj n m hR), boundary_surj n m hR⟩

theorem weight_poly (R : ℝ) (hu : u ∈ poly n m) : PolynomialData.weight R * u ∈ poly n (m+2) := by
  have hw : PolynomialData.weight (n:=n) R ∈ poly n 2 :=
    Submodule.sub_mem _ (Submodule.smul_mem _ (2:ℝ) (hom_poly (quad_hom n) le_rfl))
      (poly_const 2 (R^2))
  rw [mul_comm]
  exact poly_mul hu hw

def weighted (n m : ℕ) (R : ℝ) : poly n m →ₗ[ℝ] poly n (m+2) where
  toFun f := ⟨PolynomialData.weight R * f.val,weight_poly R f.property⟩
  map_add' _ _ := Subtype.ext (mul_add _ _ _)
  map_smul' _ _ := Subtype.ext (mul_smul_comm _ _ _)

def trial (n m : ℕ) (hR : 0 < R) : poly n m →ₗ[ℝ] poly n (m+2) :=
  (boundaryEquiv n (m+2) hR).symm.toLinearMap.comp (weighted n m R)

theorem trial_eq (hR : 0 < R) (f : poly n m) : S₂ R (trial n m hR f).val = PolynomialData.weight R * f.val :=
  congrArg Subtype.val ((boundaryEquiv n (m+2) hR).apply_symm_apply (weighted n m R f))

theorem trial_rim (hR : 0 < R) (f : poly n m) (x : E n) (hx : ‖x‖ = R) :
    S₂ R (trial n m hR f).val x = 0 := by
  rw [trial_eq,Pi.mul_apply,PolynomialData.weight_eq,hx,sub_self,zero_mul]

theorem trial_inj (hn : 0 < n) (hR : 0 < R) (m : ℕ) :
    Function.Injective ((lapMap n m).comp (trial n m hR)) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro f hf
  let v := (trial n m hR f).val
  have hc : C2 R v := fun x _ => poly_c2 (trial n m hR f).property x
  have he : EqOn v 0 (disk n R) := fun _ hx =>
    S_kernel hn hR hc (fun x _ => congrFun (congrArg Subtype.val hf) x) (trial_rim hR f) hx
  apply Subtype.ext
  apply poly_zero f.property hR
  intro x hx
  have hm := mem_disk.mpr hx.le
  have hd : fderiv ℝ v x = 0 :=
    (disk_deriv_eq (g:=fun _ => 0) hR hm (hc.diff hm) (differentiableAt_const _) he).trans
      (by simp)
  have hz : S₂ R v x = 0 := by rw [S₂,hd,he hm]; simp
  have ht : S₂ R v x = PolynomialData.weight R x * f.val x := congrFun (trial_eq hR f) x
  rw [hz,PolynomialData.weight_eq] at ht
  exact (mul_eq_zero.mp ht.symm).resolve_left (by nlinarith [norm_nonneg x])

theorem polynomial_solution (hn : 0 < n) (hR : 0 < R) (hf : f ∈ poly n m) :
    ∃ u ∈ poly n (m+2), S₁ u = f ∧ ∀ x, ‖x‖ = R → S₂ R u x = 0 := by
  obtain ⟨p,hp⟩ := LinearMap.injective_iff_surjective.mp (trial_inj hn hR m) ⟨f,hf⟩
  exact ⟨_,(trial n m hR p).property,congrArg Subtype.val hp,trial_rim hR p⟩

theorem approximation (hr : RangeCondition R α) (hf : Regular R α 0 f) :
    ∃ p : ℕ → E n → ℝ, (∀ j, p j ∈ poly n (2*j)) ∧ Uniform α p (disk n R) ∧
      ∀ x ∈ disk n R, Tendsto (fun j => p j x) atTop (𝓝 (f x)) := by
  obtain ⟨K,hf⟩ := hf.holds
  obtain ⟨B,hB,hb⟩ := extend_holder hr.pos hr.low hr.high.le hf
  let g := extend R f
  let T := 2*R+1
  have hT : 0 < T := by unfold T; linarith [hr.pos]
  have hc : Continuous g := hB.continuous hr.low
  let p (j : ℕ) := (normalizer n T j)⁻¹ • moment T j g
  have he (j : ℕ) (x : E n) (hx : x ∈ disk n R) : p j x = average T j g x := by
    have hz (y : E n) (hy : T-R ≤ ‖y‖) : g y = 0 :=
      extend_zero f (by unfold T at hy; linarith)
    change (normalizer n T j)⁻¹ * moment T j g x = _
    rw [average_moment hx hz j,div_eq_inv_mul]
  refine ⟨p,fun j => Submodule.smul_mem _ _ (moment_poly hc.continuousOn j),⟨B,B,?_⟩,?_⟩
  · intro j
    refine ⟨HolderOnWith.of_dist_le (fun x hx y hy => ?_), fun x hx => ?_⟩
    · rw [he j x hx,he j y hy]
      exact (average_holder hT hr.low hB j).dist_le _ _
    · rw [he j x hx,Real.norm_eq_abs]
      exact average_bound hb hT j x
  · intro x hx
    have h := average_tendsto hc hb hT x
    rw [show g x = f x from extend_eq hr.pos f hx] at h
    exact h.congr fun j => (he j x hx).symm

end CapillaryLp.DiskSpace.LLN.RobinProblem
