import CapillaryLp.RimSpherical
import CapillaryLp.PrincipalSlot

/-! # An adapted orthonormal frame for the tensor of radii on the boundary -/
noncomputable section

open Set Metric Filter Topology Matrix
open scoped RealInnerProductSpace ContDiff Matrix.Norms.Elementwise

namespace CapillaryLp.RankEquation

variable {n k : ℕ} {R : ℝ} {u : E n → ℝ} {x : E n}

abbrev TangentIndex (x : E n) := Fin (Module.finrank ℝ (ℝ ∙ x)ᗮ)

/-- The tangential eigenvectors are Euclidean unit vectors.
We multiply them by w to normalize them in the spherical metric. -/
structure RimFrame (u : E n → ℝ) (x : E n) where
  basis : OrthonormalBasis (TangentIndex x) ℝ (ℝ ∙ x)ᗮ
  eigen : ∀ i, ∃ t : ℝ, act (Hess u x) (basis i) = t • (basis i : E n)

theorem robin_frame (hR : 0 < R) (hu : C2 R u) (hr : Robin R u) (hx : ‖x‖ = R) :
    Nonempty (RimFrame u x) := by
  let V := (ℝ ∙ x)ᗮ
  have hm := mem_disk.mpr hx.le
  let A : E n →ₗ[ℝ] E n :=
    { toFun := act (Hess u x)
      map_add' := fun a b => by simp [act,mulVec_add]
      map_smul' := fun t a => by simp [act,mulVec_smul] }
  have ht (a : V) : A a ∈ V := by
    apply Submodule.mem_orthogonal_singleton_iff_inner_left.mpr
    change ⟪act (Hess u x) a,x⟫ = 0
    rw [inner_act,form_Hess (hu _ hm)]
    exact robin_cross hR (hu _ hm) hr hx
      (Submodule.mem_orthogonal_singleton_iff_inner_right.mp a.property)
  let T : V →ₗ[ℝ] V := (A.comp V.subtype).codRestrict V ht
  have hs : T.IsSymmetric := by
    intro a b
    change ⟪act (Hess u x) a,(b:E n)⟫ = ⟪(a:E n),act (Hess u x) b⟫
    rw [real_inner_comm (act (Hess u x) (b:E n)),inner_act,inner_act,form_Hess (hu _ hm),
      form_Hess (hu _ hm),hu.symm hm]
  refine ⟨hs.eigenvectorBasis rfl,fun i => ⟨hs.eigenvalues rfl i,?_⟩⟩
  exact congrArg V.subtype (hs.apply_eigenvectorBasis rfl i)

namespace RimFrame

variable (B : RimFrame u x)

/-- The first direction is the conormal μ. -/
def dir (R : ℝ) : Option (TangentIndex x) → E n
  | none => mu R x
  | some i => w x • (B.basis i : E n)

theorem tangent (i : TangentIndex x) : ⟪x,(B.basis i : E n)⟫ = 0 :=
  Submodule.mem_orthogonal_singleton_iff_inner_right.mp (B.basis i).property

theorem metric_tangent (i : TangentIndex x) (a : E n) :
    metric x (B.dir R (some i)) a = ⟪(B.basis i : E n),a⟫ / w x := by
  have hw := w_pos x
  rw [dir,metric_eq,D2_w,real_inner_smul_left,real_inner_smul_right,B.tangent]
  field_simp
  ring

theorem unit (hR : 0 < R) (hx : ‖x‖ = R) (i : Option (TangentIndex x)) :
    metric x (B.dir R i) (B.dir R i) = 1 := by
  cases i with
  | none => exact mu_unit hR hx
  | some i =>
    have hn : ‖(B.basis i : E n)‖ = 1 := B.basis.norm_eq_one i
    rw [B.metric_tangent,dir,real_inner_smul_right,real_inner_self_eq_norm_sq,hn]
    simp [(w_pos x).ne']

theorem orthogonal (hR : 0 < R) {i j : Option (TangentIndex x)} (hij : i ≠ j) :
    metric x (B.dir R i) (B.dir R j) = 0 := by
  cases i with
  | none =>
    cases j with
    | none => exact False.elim (hij rfl)
    | some j =>
      apply mu_normal hR
      rw [dir,real_inner_smul_right,B.tangent,mul_zero]
  | some i =>
    rw [B.metric_tangent]
    cases j with
    | none =>
      rw [dir,mu,real_inner_smul_right,real_inner_comm x,B.tangent,mul_zero,zero_div]
    | some j =>
      have ho : ⟪(B.basis i : E n),(B.basis j : E n)⟫ = 0 :=
        B.basis.orthonormal.2 (fun he => hij (congrArg some he))
      rw [dir,real_inner_smul_right,ho,mul_zero,zero_div]

/-- Every vector is the sum of its conormal and tangential projections. -/
theorem expand (hR : 0 < R) (hx : ‖x‖ = R) (a : E n) :
    ∑ i, metric x (B.dir R i) a • B.dir R i = a := by
  have hw := w_pos x
  obtain ⟨b,t,hb,rfl⟩ := split_radial hR hx a
  let y : (ℝ ∙ x)ᗮ := ⟨b,Submodule.mem_orthogonal_singleton_iff_inner_right.mpr hb⟩
  have hs : ∑ i, ⟪(B.basis i : E n),b⟫ • (B.basis i : E n) = b := by
    have hh := congrArg (fun z : (ℝ ∙ x)ᗮ => (z : E n)) (B.basis.sum_repr y)
    simp only [Submodule.coe_sum,Submodule.coe_smul,OrthonormalBasis.repr_apply_apply] at hh
    exact hh
  rw [Fintype.sum_option,add_comm]
  congr 1
  · refine Eq.trans ?_ hs
    apply Finset.sum_congr rfl
    intro i _
    rw [B.metric_tangent,dir,inner_add_right,real_inner_smul_right,real_inner_comm x,
      B.tangent,mul_zero,add_zero,smul_smul,div_mul_cancel₀ _ hw.ne']
  · rw [dir,mu_metric hR,inner_add_right,hb,real_inner_smul_right,real_inner_self_eq_norm_sq,
      hx,mu,smul_smul]
    congr 1
    field_simp
    ring

theorem robin_principal (hR : 0 < R) (hu : C2 R u) (hr : Robin R u) (hx : ‖x‖ = R) (i : Option (TangentIndex x)) :
    ∃ r : ℝ, act (Hess u x) (B.dir R i) = r • act (Hess w x) (B.dir R i) := by
  have hm := mem_disk.mpr hx.le
  have hc := hu _ hm
  have hw := w_pos x
  have sm (r : ℝ) (g : E n →L[ℝ] ℝ) (z : E n) : (r • g) z = r * g z := rfl
  cases i with
  | none =>
    refine ⟨D2 u x x x / D2 w x x x,ext_inner_right ℝ fun a => ?_⟩
    obtain ⟨b,t,hb,rfl⟩ := split_radial hR hx a
    have hp := D2_w_pos x (norm_pos_iff.mp (by rwa [hx]))
    rw [real_inner_smul_left,inner_act,inner_act,form_Hess hc,form_Hess (w_cd2 x),
      dir,mu,map_smul,map_smul]
    simp only [sm,smul_eq_mul,map_add,map_smul,
      hu.symm hm x b,(w_reg _ R).symm hm x b,
      robin_cross hR hc hr hx hb,w_cross x b hb]
    field_simp
    ring
  | some i =>
    obtain ⟨t,ht⟩ := B.eigen i
    refine ⟨w x*t,ext_inner_right ℝ fun a => ?_⟩
    rw [real_inner_smul_left,inner_act,inner_act,form_Hess hc,form_Hess (w_cd2 x),dir,
      map_smul,map_smul,sm,sm,← form_Hess hc,← inner_act,ht,real_inner_smul_left,D2_w,B.tangent]
    field_simp
    ring

def dual (R : ℝ) (i : Option (TangentIndex x)) :=
  (w x)⁻¹ • act (Hess w x) (B.dir R i)

theorem dual_pair (R : ℝ) (i : Option (TangentIndex x)) (a : E n) :
    ⟪B.dual R i,a⟫ = metric x (B.dir R i) a := by
  rw [dual,real_inner_smul_left,inner_act,form_Hess (w_cd2 x),metric_eq,inv_mul_eq_div]

variable {Y : Mat n}

private theorem self_adjoint (hY : Y.IsHermitian) (a b : E n) : ⟪act Y a,b⟫ = ⟪a,act Y b⟫ := by
  rw [real_inner_comm (act Y b) a,inner_act,inner_act,TraceEstimate.symm_form hY]

private theorem tensor_form (a b v z : E n) :
    form (symOuter a b) v z = ⟪b,v⟫ * ⟪a,z⟫ + ⟪a,v⟫ * ⟪b,z⟫ := by
  rw [symOuter,form_add,outer_form,outer_form]

private theorem tensor_ext {H Y : Mat n} (he : ∀ b c, form H b c = form Y b c) : H = Y := by
  ext i j
  simpa [form,e,Matrix.mulVec,dotProduct] using he (e j) (e i)

private theorem sym_expand (hR : 0 < R) (hx : ‖x‖ = R) (hY : Y.IsHermitian) :
    ∑ i, symOuter (B.dual R i) (act Y (B.dir R i)) = Y + Y := by
  have hs (a b : E n) :
      ∑ i, ⟪B.dual R i,a⟫ * ⟪act Y (B.dir R i),b⟫ = form Y a b := by
    simp_rw [B.dual_pair,self_adjoint hY]
    have hh := congrArg (fun z : E n => ⟪z,act Y b⟫) (B.expand hR hx a)
    simp only [sum_inner,real_inner_smul_left] at hh
    exact hh.trans ((self_adjoint hY _ _).symm.trans (inner_act _ _ _))
  apply tensor_ext
  intro a b
  rw [form_add]
  have hsum {ι : Type} [Fintype ι] (A : ι → Mat n) :
      form (∑ i, A i) a b = ∑ i, form (A i) a b := by
    simp only [form,Matrix.sum_mulVec,dotProduct_sum]
  rw [hsum]
  simp_rw [tensor_form,mul_comm ⟪act Y _,a⟫]
  rw [Finset.sum_add_distrib,hs,hs,TraceEstimate.symm_form hY b a]

/-- A linear form with vanishing mixed entries contracts against the diagonal
of a symmetric tensor in the adapted frame. -/
theorem diagonal_sum (hR : 0 < R) (hx : ‖x‖ = R) (hY : Y.IsHermitian)
    (L : Mat n →L[ℝ] ℝ)
    (hc : ∀ i, ∀ b : E n, ⟪b,B.dir R i⟫ = 0 → L (symOuter (B.dual R i) b) = 0) :
    L Y = ∑ i, L (outer (B.dual R i) (B.dual R i)) * form Y (B.dir R i) (B.dir R i) := by
  have hh := congrArg L (B.sym_expand hR hx hY)
  rw [map_sum,map_add] at hh
  have he (i : Option (TangentIndex x)) :
      L (symOuter (B.dual R i) (act Y (B.dir R i))) =
        2 * (L (outer (B.dual R i) (B.dual R i)) * form Y (B.dir R i) (B.dir R i)) := by
    let a := B.dir R i
    let v := B.dual R i
    have hz : ⟪act Y a - form Y a a • v,a⟫ = 0 := by
      rw [inner_sub_left,inner_act,real_inner_smul_left,B.dual_pair,B.unit hR hx,
        mul_one,sub_self]
    have hm := hc i _ hz
    have hs : symOuter v (act Y a - form Y a a • v) =
        symOuter v (act Y a) - form Y a a • (outer v v + outer v v) := by
      simp only [symOuter,outer,WithLp.ofLp_sub,WithLp.ofLp_smul,sub_vecMulVec,
        vecMulVec_sub,smul_vecMulVec,vecMulVec_smul,smul_add]
      abel
    change L (symOuter v (act Y a - form Y a a • v)) = 0 at hm
    rw [hs,map_sub,map_smul,map_add,smul_eq_mul] at hm
    change L (symOuter v (act Y a)) = 2 * (L (outer v v) * form Y a a)
    linear_combination hm
  simp_rw [he] at hh
  rw [← Finset.mul_sum] at hh
  linarith only [hh]

theorem slot_sum (hR : 0 < R) (hu : C2 R u) (hr : Robin R u) (hx : ‖x‖ = R)
    (hk : 1 ≤ k) (hkn : k ≤ n) (hY : Y.IsHermitian) :
    slot k (Hess u x) (Hess w x) Y =
      ∑ i, slot k (Hess u x) (Hess w x) (outer (B.dual R i) (B.dual R i)) *
        form Y (B.dir R i) (B.dir R i) := by
  apply B.diagonal_sum hR hx hY
  intro i b hb
  obtain ⟨_,he⟩ := B.robin_principal hR hu hr hx i
  have hh := isHermitian_hessianMatrix (hu _ (mem_disk.mpr hx.le))
  have hz := (slot_cross hkn hh (Hess_w_pos x).isHermitian he hb).resolve_right (by omega)
  rw [dual,symOuter_smul,map_smul,smul_eq_mul,hz,mul_zero]

end RimFrame
end CapillaryLp.RankEquation
