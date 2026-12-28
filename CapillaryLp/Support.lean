import CapillaryLp.Model

/-! # The supporting hyperplane and the height -/
noncomputable section

open Set Metric Filter Topology
open scoped RealInnerProductSpace ContDiff

namespace CapillaryLp

variable {n : ℕ} {R : ℝ} {u v : E n → ℝ} {x y : E n}

theorem along_mem (hx : x ∈ disk n R) (hy : y ∈ disk n R)
    {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) : x + t • (y-x) ∈ disk n R := by
  rw [show x + t • (y-x) = (1-t) • x + t • y by module]
  exact disk_convex n R hx hy (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel _ _)

theorem along_mem' (hR : 0 ≤ R) (hx : x ∈ disk n R)
    {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) : t • x ∈ disk n R := by
  simpa using along_mem (zero_mem_disk n hR) hx ht

theorem along_deriv {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : E n → F} {a : E n} {t : ℝ} (hf : DifferentiableAt ℝ f (x + t • a)) :
    HasDerivAt (fun s : ℝ => f (x + s • a)) (fderiv ℝ f (x + t • a) a) t :=
  hf.hasFDerivAt.comp_hasDerivAt _ (line_deriv x a t)

theorem along_D_deriv {a b : E n} {t : ℝ}
    (hu : DifferentiableAt ℝ (fderiv ℝ u) (x + t • a)) :
    HasDerivAt (fun s : ℝ => fderiv ℝ u (x + s • a) b)
      (D2 u (x + t • a) a b) t := by
  simpa only [map_zero, zero_add, add_zero, D2] using
    (along_deriv hu).clm_apply (hasDerivAt_const t b)

theorem strict_tangent (hu : C2 R u)
    (hp : ∀ z ∈ disk n R, ∀ h : E n, h ≠ 0 → 0 < D2 u z h h)
    (hx : x ∈ disk n R) (hy : y ∈ disk n R) (hxy : x ≠ y) :
    u x + fderiv ℝ u x (y-x) < u y := by
  let a := y-x
  let f (s : ℝ) := u (x + s • a)
  let g (s : ℝ) := fderiv ℝ u (x + s • a) a
  have hd (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) : HasDerivAt f (g t) t :=
    along_deriv (hu.diff (along_mem hx hy ht))
  have he (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) :
      HasDerivAt g (D2 u (x+t • a) a a) t :=
    along_D_deriv (hu.diffD (along_mem hx hy ht))
  have hm : StrictMonoOn g (Icc 0 1) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc _ _)
      (fun t ht => (he t ht).continuousAt.continuousWithinAt) ?_
    intro t ht
    have ht' := interior_subset ht
    rw [(he t ht').deriv]
    exact hp _ (along_mem hx hy ht') _ (sub_ne_zero.mpr hxy.symm)
  obtain ⟨t,ht,heq⟩ := exists_hasDerivAt_eq_slope f g zero_lt_one
    (fun s hs => (hd s hs).continuousAt.continuousWithinAt)
    (fun s hs => hd s (Ioo_subset_Icc_self hs))
  have h := (hm (left_mem_Icc.mpr zero_le_one) (Ioo_subset_Icc_self ht) ht.1).trans_eq heq
  simp [f,g,a] at h
  rw [map_sub]
  linarith

namespace Cap

theorem strict (hu : Cap R u) (hx : x ∈ disk n R) (hy : y ∈ disk n R) (hxy : x ≠ y) :
    plane (point u x) y < u y := by
  rw [plane_point]
  exact strict_tangent hu.reg hu.pos hx hy hxy

theorem le (hu : Cap R u) (hx : x ∈ disk n R) (hy : y ∈ disk n R) :
    plane (point u x) y ≤ u y := by
  rcases eq_or_ne x y with rfl | h
  · exact (plane_point_self _ _).le
  · exact (hu.strict hx hy h).le

theorem grad_inj (hu : Cap R u) : InjOn (gradient u) (disk n R) := by
  intro x hx y hy he
  by_contra h
  have hi := hu.strict hx hy h
  have hj := hu.strict hy hx (Ne.symm h)
  simp only [plane,point, height, ← inner_gradient_left, he] at hi hj
  linarith

theorem point_inj (hu : Cap R u) : InjOn (point u) (disk n R) :=
  fun _ hx _ hy he => hu.grad_inj hx hy (congrArg Prod.fst he)

theorem height_le (hu : Cap R u) (hx : x ∈ disk n R) : height u x ≤ u 0 := by
  simpa [plane,point] using hu.le hx (zero_mem_disk n ((norm_nonneg _).trans (mem_disk.mp hx)))

theorem height_pos_ray (hu : Cap R u) (hR : 0 < R) (hy : ‖y‖ = R)
    {t : ℝ} (ht : 0 ≤ t) (ht' : t < 1) : 0 < height u (t • y) := by
  have hb : y ∈ disk n R := mem_disk.mpr hy.le
  have hx := along_mem' hR.le hb ⟨ht,ht'.le⟩
  have hn : t • y ≠ y := by
    intro he
    have h := congrArg norm he
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg ht,hy] at h
    nlinarith
  have hl := hu.strict hb hx hn.symm
  rw [plane_point,map_sub,map_smul,smul_eq_mul,hu.robin _ hy] at hl
  have hh := hu.le hx hb
  rw [plane_point,map_sub,map_smul,smul_eq_mul] at hh
  rw [height,map_smul,smul_eq_mul]
  apply pos_of_mul_pos_right _ (sub_nonneg.mpr ht'.le)
  linarith only [hl,mul_le_mul_of_nonneg_left hh ht]

theorem height_pos (hu : Cap R u) (hn : 0 < n) (hx : ‖x‖ < R) : 0 < height u x := by
  have hR := lt_of_le_of_lt (norm_nonneg x) hx
  by_cases hx0 : x = 0
  · let e : E n := EuclideanSpace.single ⟨0,hn⟩ R
    have he : ‖e‖ = R := by
      change ‖PiLp.single 2 (β := fun _ : Fin n => ℝ) (⟨0,hn⟩ : Fin n) R‖ = R
      rw [PiLp.norm_single,Real.norm_eq_abs,abs_of_pos hR]
    simpa [hx0] using hu.height_pos_ray hR he le_rfl zero_lt_one
  have hp := norm_pos_iff.mpr hx0
  have he : ‖(R / ‖x‖) • x‖ = R := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (div_pos hR hp),div_mul_cancel₀ _ hp.ne']
  have h := hu.height_pos_ray hR he (div_pos hp hR).le ((div_lt_one hR).mpr hx)
  rwa [smul_smul,div_mul_div_cancel₀ hR.ne',div_self hp.ne',one_smul] at h

theorem height_nn (hu : Cap R u) (hn : 0 < n) (hx : x ∈ disk n R) : 0 ≤ height u x := by
  rcases (mem_disk.mp hx).lt_or_eq with h|h
  · exact (hu.height_pos hn h).le
  · exact (height_boundary hu.robin h).symm.le

theorem point_mem (hu : Cap R u) (hn : 0 < n) (hx : x ∈ disk n R) :
    point u x ∈ body R u :=
  ⟨hu.height_nn hn hx,fun _ hy => hu.le hx hy⟩

theorem pole_min (hu : Cap R u) (he : EvenOn R u) (hx : x ∈ disk n R) :
    u 0 ≤ u x := by
  have h0 := zero_mem_disk n ((norm_nonneg _).trans (mem_disk.mp hx))
  have h := hu.le h0 hx
  have h' := hu.le h0 (show -x ∈ disk n R by simpa using hx)
  rw [plane_point,he x hx,sub_zero,map_neg] at h'
  rw [plane_point,sub_zero] at h
  linarith

theorem support_pos (hu : Cap R u) (hn : 0 < n) (hR : 0 < R)
    (he : EvenOn R u) (hx : x ∈ disk n R) : 0 < u x := by
  have h := hu.height_pos (x := 0) hn (by simpa)
  rw [height_zero] at h
  exact h.trans_le (hu.pole_min he hx)

end Cap

end CapillaryLp

