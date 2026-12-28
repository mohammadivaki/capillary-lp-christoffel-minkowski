import CapillaryLp.RankFrame

/-! # The diagonal entries of the linearization of σₖ^(1/k) in the adapted frame -/
noncomputable section

open Set Metric Filter Topology Matrix
open scoped RealInnerProductSpace ContDiff Matrix.Norms.Elementwise

namespace CapillaryLp.RankEquation.RimFrame

variable {n k : ℕ} {R d : ℝ} {u f : E n → ℝ} {x a : E n} {Y : Mat n}
    (B : RimFrame u x)

def coeff (R : ℝ) (k : ℕ) (i : Option (TangentIndex x)) :=
  linear k u x (outer (B.dual R i) (B.dual R i))

theorem coeff_normal (hR : 0 < R) (k : ℕ) :
    B.coeff R k none = normalCoefficient R k u x := by
  unfold coeff normalCoefficient
  congr 1
  apply form_ext
  intro a b
  rw [outer_form,B.dual_pair,B.dual_pair,normalTensor_form hR]
  rfl

theorem principal_component (h : RankEquation R k d f u) (hx : ‖x‖ = R)
    (i : Option (TangentIndex x)) (a : E n) :
    tau (support u) x (B.dir R i) a =
      tau (support u) x (B.dir R i) (B.dir R i) * metric x (B.dir R i) a := by
  obtain ⟨r,hr⟩ := B.principal h hx i
  have hc := h.reg.c3.c2 _ (mem_disk.mpr hx.le)
  have he (z : E n) : tau (support u) x (B.dir R i) z = r * metric x (B.dir R i) z := by
    rw [tau_support hc,← form_Hess hc,← inner_act,hr,real_inner_smul_left,inner_act,
      form_Hess (w_cd2 x),metric_eq,mul_div_assoc]
  rw [he,he,B.unit h.radius hx,mul_one]

theorem tau_diagonal (h : RankEquation R k d f u) (hx : ‖x‖ = R)
    {i j : Option (TangentIndex x)} (hij : i ≠ j) :
    tau (support u) x (B.dir R i) (B.dir R j) = 0 := by
  rw [B.principal_component h hx,B.orthogonal h.radius hij,mul_zero]

/-- At a singular point one of the vectors of the adapted frame is null. -/
theorem null_direction (h : RankEquation R k d f u) (hx : ‖x‖ = R)
    (ha : a ≠ 0) (he : D2 u x a a = 0) :
    ∃ i, D2 u x (B.dir R i) (B.dir R i) = 0 := by
  have hm := mem_disk.mpr hx.le
  have hc := h.reg.c3.c2 _ hm
  have hz := null_act (a:=a) (h.psd hm) (by rwa [form_Hess hc])
  by_contra! hne
  apply ha
  refine (B.expand h.radius hx a).symm.trans (Finset.sum_eq_zero fun i _ => ?_)
  have ht : D2 u x (B.dir R i) a = 0 := by
    rw [h.reg.c3.c2.symm hm _ a,← form_Hess hc,← inner_act,hz,inner_zero_left]
  have hev := congrArg (D2 u x (B.dir R i)) (B.expand h.radius hx a)
  rw [map_sum,Finset.sum_eq_single i,ht,map_smul,smul_eq_mul] at hev
  · rw [(mul_eq_zero.mp hev).resolve_right (hne i),zero_smul]
  · intro j _ hji
    have hz' := B.tau_diagonal h hx hji.symm
    rw [tau_support hc,div_eq_zero_iff] at hz'
    rw [map_smul,hz'.resolve_right (w_pos x).ne',smul_zero]
  · simp

theorem mixed_zero (h : RankEquation R k d f u) (hx : ‖x‖ = R)
    (i : Option (TangentIndex x)) {b : E n} (hb : ⟪b,B.dir R i⟫ = 0) :
    linear k u x (symOuter (B.dual R i) b) = 0 := by
  obtain ⟨_,he⟩ := B.principal h hx i
  have hm := mem_disk.mpr hx.le
  rw [h.linear_eq hm,dual,symOuter_smul,map_smul,smul_eq_mul,
    lin_cross h.degree h.dim.le (h.psd hm).isHermitian (h.level _ hm) he hb,
    mul_zero,mul_zero]

theorem contraction (h : RankEquation R k d f u) (hx : ‖x‖ = R) (hY : Y.IsHermitian) :
    linear k u x Y = ∑ i, B.coeff R k i * form Y (B.dir R i) (B.dir R i) := by
  exact B.diagonal_sum h.radius hx hY (linear k u x) (fun i _ hb => B.mixed_zero h hx i hb)

end CapillaryLp.RankEquation.RimFrame
