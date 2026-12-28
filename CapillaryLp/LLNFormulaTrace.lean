import CapillaryLp.LLNFormulaParity

/-! # Independence of the extension in the boundary operator T -/

noncomputable section

open Set Metric Filter Topology
open scoped NNReal RealInnerProductSpace ContDiff Matrix.Norms.Elementwise

namespace CapillaryLp.DiskSpace.LLN

variable {n : ℕ} {R N : ℝ} {u v y h : E n → ℝ} {x a : E n}
    {A : E n → DualMat n} {β : E n → E n}

def tangent (ξ a : E n) : E n := a - ⟪ξ,a⟫ • ξ

theorem tangent_ortho {ξ : E n} (hξ : ‖ξ‖ = 1) (a : E n) : ⟪ξ,tangent ξ a⟫ = 0 := by
  simp [tangent,inner_sub_right,real_inner_smul_right,hξ]

theorem tangent_norm {ξ : E n} (hξ : ‖ξ‖ = 1) (i : Fin n) :
    ‖tangent ξ (e i)‖^2 = 1 - (ξ i)^2 := by
  have he : ‖e i‖ = 1 := by simp [e]
  have hi : ⟪ξ,e i⟫ = ξ i := by simp [e]
  rw [tangent,norm_sub_sq_real,real_inner_smul_right,real_inner_comm ξ (e i),hi,
    norm_smul,Real.norm_eq_abs,he,hξ,mul_pow,sq_abs]
  ring

theorem coordinate_sum (ξ : E n) : ∑ i : Fin n, ξ i • e i = ξ := by
  simpa [OrthonormalBasis.repr_apply_apply,EuclideanSpace.basisFun_apply,e,
    EuclideanSpace.inner_single_left] using (EuclideanSpace.basisFun (Fin n) ℝ).sum_repr ξ

theorem coordinate_squares {ξ : E n} (hξ : ‖ξ‖ = 1) : ∑ i : Fin n, (ξ i)^2 = 1 := by
  have he : ‖ξ‖^2 = 1 := by rw [hξ,one_pow]
  rw [EuclideanSpace.norm_sq_eq] at he
  simpa only [Real.norm_eq_abs,sq_abs] using he

theorem tangent_trace {ξ : E n} (hξ : ‖ξ‖ = 1) (B : Bil n) :
    ∑ i : Fin n, B (tangent ξ (e i)) (tangent ξ (e i)) =
      (∑ i : Fin n, B (e i) (e i)) - B ξ ξ := by
  have h (i : Fin n) : B (tangent ξ (e i)) (tangent ξ (e i)) =
      B (e i) (e i) - B (ξ i • e i) ξ - B ξ (ξ i • e i) + (ξ i)^2 * B ξ ξ := by
    have hi : ⟪ξ,e i⟫ = ξ i := by simp [e]
    simp [tangent,hi]
    ring
  simp only [h,Finset.sum_add_distrib,Finset.sum_sub_distrib,← Finset.sum_mul,
    coordinate_squares hξ,← map_sum,coordinate_sum]
  have he : (∑ i : Fin n, B (ξ i • e i) ξ) = B ξ ξ := by
    change (∑ i : Fin n, B.flip ξ (ξ i • e i)) = _
    rw [← map_sum,coordinate_sum]
    rfl
  rw [he]
  ring

theorem tangent_norm_sum {ξ : E n} (hξ : ‖ξ‖ = 1) :
    ∑ i : Fin n, ‖tangent ξ (e i)‖^2 = (n:ℝ) - 1 := by
  simp [tangent_norm hξ,Finset.sum_sub_distrib,coordinate_squares hξ]

theorem D2_zero_rim (hR : 0 < R) (hu : ∀ z, ‖z‖ = R → ContDiffAt ℝ 2 u z) (hz : ∀ z, ‖z‖ = R → u z = 0)
    (hx : ‖x‖ = R) (ha : ⟪x,a⟫ = 0) :
    R^2 * D2 u x a a = ‖a‖^2 * fderiv ℝ u x x := by
  let f (z : E n) := fderiv ℝ u z a
  let g (z : E n) := fderiv ℝ u z z
  let l (z : E n) := ⟪z,a⟫
  let F (z : E n) := R^2 * f z - l z * g z
  have he (z : E n) (h : ‖z‖ = R) : F z = 0 := by
    have hc : ⟪z,R^2 • a - ⟪z,a⟫ • z⟫ = 0 := by
      rw [inner_sub_right,real_inner_smul_right,real_inner_smul_right,real_inner_self_eq_norm_sq,h]
      ring
    have hh := rim_min hR (cd2_diff (hu _ h)) h hc
      (fun y hy => by rw [hz z h,hz y hy])
    rw [map_sub,map_smul,map_smul] at hh
    exact hh
  have hd := cd2_diffD (hu _ hx)
  have hi : DifferentiableAt ℝ (fun z : E n => z) x := differentiableAt_id
  have hf : DifferentiableAt ℝ f x := hd.clm_apply (differentiableAt_const a)
  have hg : DifferentiableAt ℝ g x := hd.clm_apply hi
  have hl : DifferentiableAt ℝ l x := hi.inner ℝ (differentiableAt_const a)
  have hff : DifferentiableAt ℝ (fun z => R^2 * f z) x := (differentiableAt_const _).mul hf
  have hgg : DifferentiableAt ℝ (fun z => l z * g z) x := hl.mul hg
  have hF : DifferentiableAt ℝ F x := hff.sub hgg
  have h := rim_min hR hF hx ha (fun y hy => by rw [he x hx,he y hy])
  have hf' : fderiv ℝ f x a = D2 u x a a := by
    unfold f
    rw [fderiv_clm_apply hd (differentiableAt_const a)]
    simp [D2]
  have hl' : fderiv ℝ l x a = ‖a‖^2 := by
    unfold l
    rw [fderiv_inner_apply ℝ hi (differentiableAt_const a)]
    simp
  unfold F at h
  rw [fderiv_fun_sub hff hgg,fderiv_fun_mul (differentiableAt_const (R^2)) hf,
    fderiv_fun_mul hl hg] at h
  rw [mul_comm (‖a‖^2)]
  simpa [show l x = 0 from ha,hf',hl',g,sub_eq_zero] using h

theorem tangentialLap_zero_rim (hR : 0 < R) (hu : ∀ z, ‖z‖ = R → ContDiffAt ℝ 2 u z) (hz : ∀ z, ‖z‖ = R → u z = 0)
    (hx : ‖x‖ = R) : tangentialLap R u x = 0 := by
  let ξ := outward R x
  have hξ : ‖ξ‖ = 1 := outward_unit hR hx
  have he : x = R • ξ := by simp [ξ,outward,smul_smul,hR.ne']
  have ht (i : Fin n) : ⟪x,tangent ξ (e i)⟫ = 0 := by
    rw [he,real_inner_smul_left,tangent_ortho hξ,mul_zero]
  have hh := Finset.sum_congr (s₁ := Finset.univ) rfl
    (fun i _ => D2_zero_rim hR hu hz hx (ht i))
  rw [← Finset.mul_sum,tangent_trace hξ,← Finset.sum_mul,tangent_norm_sum hξ] at hh
  change R^2 * (lap u x - D2 u x ξ ξ) = _ at hh
  change lap u x - D2 u x ξ ξ - ((n:ℝ)-1) / R * fderiv ℝ u x ξ = 0
  have hf : fderiv ℝ u x x = R * fderiv ℝ u x ξ := by
    exact (congrArg (fderiv ℝ u x) he).trans (map_smul (fderiv ℝ u x) R ξ)
  rw [hf] at hh
  field_simp
  apply mul_left_cancel₀ hR.ne'
  linarith only [hh]

theorem D2_zero_trace (hR : 0 < R) (hu : C2 R u) (hz : ∀ z, ‖z‖ = R → u z = 0)
    (hx : ‖x‖ = R) (ha : ⟪x,a⟫ = 0) :
    R^2 * D2 u x a a = ‖a‖^2 * fderiv ℝ u x x := by
  exact D2_zero_rim hR (fun _ h => hu _ (mem_disk.mpr h.le)) hz hx ha

theorem tangentialLap_zero_trace (hR : 0 < R) (hu : C2 R u) (hz : ∀ z, ‖z‖ = R → u z = 0)
    (hx : ‖x‖ = R) : tangentialLap R u x = 0 := by
  exact tangentialLap_zero_rim hR (fun _ h => hu _ (mem_disk.mpr h.le)) hz hx

theorem tangentialLap_sub_at (R : ℝ) (hu : ContDiffAt ℝ 2 u x) (hv : ContDiffAt ℝ 2 v x) :
    tangentialLap R (u-v) x = tangentialLap R u x - tangentialLap R v x := by
  have hh : ContDiffAt ℝ 2 ((-1:ℝ) • v) x := contDiffAt_const.smul hv
  have he := D2_add hu hh
  rw [D2_smul hv] at he
  have hi : D2 (u-v) x = D2 u x - D2 v x := by simpa [sub_eq_add_neg] using he
  simp [tangentialLap,lap,hi,fderiv_sub (cd2_diff hu) (cd2_diff hv),Finset.sum_sub_distrib]
  ring

theorem tangentialLap_sub (hu : C2 R u) (hv : C2 R v) (hx : x ∈ disk n R) :
    tangentialLap R (u-v) x = tangentialLap R u x - tangentialLap R v x := by
  exact tangentialLap_sub_at R (hu x hx) (hv x hx)

theorem T_congr (hR : 0 < R) (hu : C2 R u) (hv : C2 R v)
    (he : ∀ z, ‖z‖ = R → u z = v z) (hx : ‖x‖ = R) : T R u x = T R v x := by
  have h : C2 R (u-v) := fun z hz => (hu z hz).sub (hv z hz)
  have hh := tangentialLap_zero_trace hR h (fun z hz => sub_eq_zero.mpr (he z hz)) hx
  rw [tangentialLap_sub hu hv (mem_disk.mpr hx.le),sub_eq_zero] at hh
  rw [T,T,hh,he x hx]

theorem reflect_c2 (hu : C2 R u) : C2 R (reflect u) := by
  intro z hz
  exact (hu (-z) (by simpa using hz)).comp z contDiffAt_id.neg

theorem J_reflect_trace {f g : E n → ℝ} (hR : 0 < R)
    (hy : C2 R y) (hf : C2 R f) (ey : EqOn (reflect y) f (disk n R))
    (hh : C2 R h) (hg : C2 R g) (eh : ∀ z, ‖z‖ = R → h (-z) = g z) (hx : ‖x‖ = R) :
    J R f g x = J R y h (-x) := by
  have hJ := J_reflect hR hy hf ey hh (reflect_c2 hh) (fun _ _ => rfl) (mem_disk.mpr hx.le)
  unfold J at hJ ⊢
  rwa [← T_congr hR (reflect_c2 hh) hg eh hx]

end CapillaryLp.DiskSpace.LLN
