import CapillaryLp.Displacement

/-! # The radial derivative of the variation at the rim -/
noncomputable section

open Set Metric Filter Topology TauCeti
open scoped NNReal RealInnerProductSpace ContDiff

namespace CapillaryLp.DiskSpace

variable {ι : Type} {n : ℕ} {R : ℝ} {α : ℝ≥0} {x y : E n}
    {X Y Z : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {f f' : E n → X} {g : E n → Y} {D : E n → E n →L[ℝ] X} {m j : ℕ}
    {u v : E n → ℝ} {a b : E n}

variable {F H : ι → E n → X} {G : ι → E n → Y}
    {r t : ℝ} {T : ι → ℝ} {Φ : ℝ → E n → E n}

variable {V : E n → E n}


theorem displace_zero (hR : 0 < R) (V : E n → E n) : displace R V 0 = id := by
  ext
  simp [displace,Real.sqrt_sq hR.le,hR.ne']

theorem displace_speed (hR : 0 < R) (V : E n → E n) (x : E n) :
    HasDerivAt (fun t => displace R V t x) (V x) 0 := by
  have h : HasDerivAt (fun t : ℝ => R^2 + t^2 * deformScale R V x) 0 0 := by
    simpa using (((hasDerivAt_id' (0:ℝ)).pow 2).mul_const (deformScale R V x)).const_add (R^2)
  have he := (hasDerivAt_const (0:ℝ) R).div (h.sqrt (by simp; positivity)) (by simp; positivity)
  have hd := he.smul (line_deriv x (V x) 0)
  simp [Real.sqrt_sq hR.le,hR.ne'] at hd
  exact hd

theorem Tangent.scale_radial (h : Tangent R V) (hR : 0 < R) (hx : ‖x‖ = R) :
    HasDerivAt (fun t : ℝ => deformScale R V (x+t • x)) 0 0 := by
  have hd := fderiv_line ((h.reg _ (mem_disk.mpr hx.le)).differentiableAt (by simp)) x
  rw [h.radial x hx] at hd
  have hq : HasDerivAt (fun t : ℝ => q R (x+t • x)) 2 0 := by
    have hc := fderiv_line (q_deriv R x).differentiableAt x
    rw [(q_deriv R x).fderiv,J_apply,real_inner_self_eq_norm_sq,hx,div_mul_cancel₀ _ (by positivity)] at hc
    exact hc
  have ht := (hd.inner ℝ hd).mul (hq.const_sub 2)
  simp only [zero_smul,add_zero,q_one hR hx] at ht
  convert ht using 1
  · rfl
  · ring

theorem Tangent.displace_radial (h : Tangent R V) (hR : 0 < R) (t : ℝ) (hx : ‖x‖ = R) :
    fderiv ℝ (displace R V t) x x = displace R V t x := by
  have hm := mem_disk.mpr hx.le
  have hc : ContDiffAt ℝ ∞ (displace R V t) x :=
    (displace_cd hR h.reg t hm).comp x (contDiffAt_const.prodMk contDiffAt_id)
  have hv := fderiv_line ((h.reg _ hm).differentiableAt (by simp)) x
  rw [h.radial x hx] at hv
  have hg := ((h.scale_radial hR hx).const_mul (t^2)).const_add (R^2)
  have hp := scale_positive hR hm V t
  have hs := (hasDerivAt_const (0:ℝ) R).div (hg.sqrt (by simpa using hp.ne'))
    (by simpa using (Real.sqrt_pos.mpr hp).ne')
  have hf := hs.smul ((line_deriv x x 0).add (hv.const_smul t))
  simp only [Pi.div_apply,mul_zero,zero_mul,zero_div,sub_zero,zero_smul,add_zero] at hf
  exact (fderiv_line (hc.differentiableAt (by simp)) x).unique hf

theorem dir_moves (hR : 0 < R) (a : E n) : ∃ r, Moves R r (displace R (dir R a)) (dir R a) := by
  obtain ⟨r,hr,hm⟩ := dir_interval hR a
  have h := dir_tangent R a
  exact ⟨r,hr,fun t _ _ hx => displace_cd hR h.reg t hx,hm,
    fun t _ _ hx => displace_sphere hR h t hx,fun t _ _ hx => h.displace_radial hR t hx,
    displace_zero hR _,fun x _ => displace_speed hR _ x⟩


end CapillaryLp.DiskSpace

