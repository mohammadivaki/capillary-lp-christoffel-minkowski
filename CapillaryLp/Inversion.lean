import CapillaryLp.ClosedJet

/-! # Inversion in the boundary sphere -/
noncomputable section

open Set Metric Filter Topology TauCeti
open scoped NNReal RealInnerProductSpace ContDiff

namespace CapillaryLp.DiskSpace

variable {n : ℕ} {R : ℝ} {α β : ℝ≥0} {x y : E n}

def outer (n : ℕ) (R : ℝ) : Set (E n) := {x | R ≤ ‖x‖}

def q (R : ℝ) (x : E n) := ‖x‖ ^ 2 / R ^ 2
def J (n : ℕ) (R : ℝ) : Bil n := (2 / R ^ 2) • innerSL ℝ
def invPt (R : ℝ) (x : E n) : E n := (q R x)⁻¹ • x

def mirror (x : E n) : E n →L[ℝ] E n :=
  ContinuousLinearMap.id ℝ _ - ((2 / ‖x‖^2) • innerSL ℝ x).smulRight x

theorem outer_closed (n : ℕ) (R : ℝ) : IsClosed (outer n R) :=
  isClosed_le continuous_const continuous_norm

theorem outer_ne (hR : 0 < R) (hx : x ∈ outer n R) : x ≠ 0 :=
  norm_pos_iff.mp (hR.trans_le hx)

theorem q_pos (hR : 0 < R) (hx : x ≠ 0) : 0 < q R x := by unfold q; positivity

theorem q_one (hR : 0 < R) (hx : ‖x‖ = R) : q R x = 1 := by simp [q,hx,hR.ne']

theorem q_ge (hR : 0 < R) (hx : x ∈ outer n R) : 1 ≤ q R x :=
  (one_le_div (by positivity : 0 < R^2)).mpr (pow_le_pow_left₀ hR.le hx _)

theorem J_apply (R : ℝ) (a b : E n) : J n R a b = 2 / R^2 * ⟪a,b⟫ := rfl

theorem q_cd (R : ℝ) (n : ℕ) {m : WithTop ℕ∞} : ContDiff ℝ m (q (n:=n) R) :=
  by
    have hs : ContDiff ℝ m (fun z : E n => ‖z‖^2) := by
      simpa only [real_inner_self_eq_norm_sq,id] using
        (contDiff_id (E:=E n) (n:=m) (𝕜:=ℝ)).inner ℝ contDiff_id
    exact hs.div_const _

theorem q_deriv (R : ℝ) (x : E n) : HasFDerivAt (q R) (J n R x) x := by
  have hd := ((hasFDerivAt_id (𝕜 := ℝ) x).inner ℝ (hasFDerivAt_id (𝕜 := ℝ) x)).const_smul ((R^2)⁻¹)
  have he : q (n:=n) R = (fun z => (R^2)⁻¹ • ⟪z,z⟫) := by ext; simp [q,div_eq_mul_inv,mul_comm]
  rw [he]
  convert! hd using 1
  apply ContinuousLinearMap.ext
  intro a
  simp [J_apply,fderivInnerCLM,real_inner_comm a x]
  ring

theorem invPt_cd (hR : 0 < R) (hx : x ≠ 0) {m : WithTop ℕ∞} : ContDiffAt ℝ m (invPt R) x :=
  (((q_cd R n).contDiffAt).inv (q_pos hR hx).ne').smul contDiffAt_id

theorem invPt_rim (hR : 0 < R) (hx : ‖x‖ = R) : invPt R x = x := by
  simp [invPt,q_one hR hx]

theorem invPt_norm (hR : 0 < R) (hx : x ≠ 0) : ‖invPt R x‖ = R^2 / ‖x‖ := by
  rw [invPt,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr (q_pos hR hx)),q]
  field_simp

theorem invPt_mem (hR : 0 < R) : MapsTo (invPt R) (outer n R) (disk n R) := by
  intro z hz
  have h := outer_ne hR hz
  rw [mem_disk,invPt_norm hR h,div_le_iff₀ (norm_pos_iff.mpr h),sq]
  exact mul_le_mul_of_nonneg_left hz hR.le

theorem mirror_apply (x a : E n) : mirror x a = a - (2 / ‖x‖^2 * ⟪x,a⟫) • x := by
  simp [mirror]

theorem mirror_eq (hR : 0 < R) (x a : E n) : mirror x a = a - (J n R x a) • invPt R x := by
  rw [mirror_apply,J_apply,invPt,q,smul_smul]
  congr 2
  rw [inv_div]
  field_simp

theorem mirror_cd (hx : x ≠ 0) {m : WithTop ℕ∞} : ContDiffAt ℝ m mirror x :=
  by
    have hs : ContDiffAt ℝ m (fun z : E n => ‖z‖^2) x := by
      simpa only [real_inner_self_eq_norm_sq,id] using (contDiffAt_id (x:=x) (n:=m) (𝕜:=ℝ)).inner ℝ contDiffAt_id
    exact contDiffAt_const.sub (((contDiffAt_const.div hs
      (by simpa using hx)).smul (innerSL ℝ).contDiff.contDiffAt).smulRight contDiffAt_id)

theorem invPt_deriv (hR : 0 < R) (hx : x ≠ 0) :
    HasFDerivAt (invPt R) ((q R x)⁻¹ • mirror x) x := by
  have hi := (hasFDerivAt_inv (q_pos hR hx).ne').comp x (q_deriv R x)
  have hd := hi.smul (hasFDerivAt_id (𝕜 := ℝ) x)
  convert! hd using 1
  apply ContinuousLinearMap.ext
  intro a
  simp [mirror_eq hR,invPt,smul_sub,smul_smul]
  module

theorem mirror_inner (hx : x ≠ 0) (a b : E n) : ⟪mirror x a,mirror x b⟫ = ⟪a,b⟫ := by
  simp only [mirror_apply,inner_sub_left,inner_sub_right,real_inner_smul_left,
    real_inner_smul_right,real_inner_self_eq_norm_sq,real_inner_comm a x]
  field_simp
  ring

theorem mirror_norm (hx : x ≠ 0) (a : E n) : ‖mirror x a‖ = ‖a‖ := by
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (by simpa using mirror_inner hx a a)

theorem mirror_inv (hx : x ≠ 0) (a : E n) : mirror x (mirror x a) = a := by
  simp only [mirror_apply,inner_sub_right,real_inner_smul_right,real_inner_self_eq_norm_sq]
  have he : 2 / ‖x‖^2 * ⟪x,a⟫ * ‖x‖^2 = 2 * ⟪x,a⟫ := by field_simp
  rw [he]
  module

end CapillaryLp.DiskSpace

