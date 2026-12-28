import CapillaryLp.LLNSphereLocal

/-! # Solvability of the shifted Laplacian on a sphere -/

noncomputable section

open Set Metric Filter Topology
open scoped NNReal RealInnerProductSpace ContDiff Matrix.Norms.Elementwise

namespace CapillaryLp.DiskSpace.LLN

variable {n : ℕ} {R N : ℝ} {u v y h : E n → ℝ} {x a : E n}
    {A : E n → DualMat n} {β : E n → E n}

variable {α : ℝ≥0} {f : E n → ℝ}

theorem radial_three (hn : 0 < n) (hr : RangeCondition R α)
    (hf : Regular R α 1 f) (hv : ∀ x, x ≠ 0 → localRegular α 2 v x)
    (he : ∀ x, x ≠ 0 → lap v x = radialCoeff R x * (onRays R f x + v x))
    (hx : x ≠ 0) : localRegular α 3 v x := by
  obtain ⟨r,hp,hreg⟩ := hv _ hx
  let t := min r (‖x‖/2)
  have ht : 0 < t := lt_min hp.pos (half_pos (norm_pos_iff.mpr hx))
  have hr' : RangeCondition t α := ⟨ht,hr.low,hr.high⟩
  have hne (z : E n) (hz : z ∈ disk n t) : z+x ≠ 0 := by
    intro hg
    have hh := (mem_disk.mp hz).trans (min_le_right r (‖x‖/2))
    rw [eq_neg_of_add_eq_zero_left hg,norm_neg] at hh
    linarith [norm_pos_iff.mpr hx]
  have hc (z : E n) (hz : z ∈ disk n t) : ContDiffAt ℝ 2 v (z+x) := by
    simpa using (hv _ (hne _ hz)).cd
  have ha : Regular t α 1 (shift x (radialCoeff R)) :=
    regular_smooth hr.high.le (fun _ hz => shift_cd (radialCoeff_smooth R (hne _ hz))) _
  have hb : Regular t α 1 (shift x (onRays R f)) :=
    regular_compose hf hr' (G:=shift x (project R))
      (fun z hz => shift_cd (project_smooth R (hne _ hz)))
      (fun _ hz => mem_disk.mpr (project_norm hr.pos (hne _ hz)).le)
  have hd := (regular_shrink hreg hr' (min_le_left _ _)).down
  have hh : Regular t α 1 (lap (shift x v)) := by
    refine (ha.mul (hb.add hd) hr.low).congr ?_
    intro z hz
    rw [shift_lap (hc z hz),he _ (hne _ hz)]
    rfl
  exact ⟨_,⟨by positivity,hr.low,hr.high⟩,
    lap_regular_three hn hr' (fun z hz => shift_cd (hc z hz)) hh⟩

def rimBump (n : ℕ) {R : ℝ} (hR : 0 < R) : ContDiffBump (0:E n) :=
  ⟨R/4,R/2,by positivity,by linarith⟩

def rimCutoff (n : ℕ) {R : ℝ} (hR : 0 < R) (z : E n) := 1 - rimBump n hR z

theorem rimCutoff_smooth (n : ℕ) (hR : 0 < R) : ContDiff ℝ ∞ (rimCutoff n hR) :=
  contDiff_const.sub (rimBump n hR).contDiff

theorem rimCutoff_one (hR : 0 < R) (hx : ‖x‖ = R) : rimCutoff n hR x = 1 := by
  have he : rimBump n hR x = 0 := (rimBump n hR).zero_of_le_dist (by
    rw [dist_zero_right,hx]; change R/2 ≤ R; linarith)
  simp [rimCutoff,he]

theorem rimCutoff_zero (hR : 0 < R) :
    ∃ r : ℝ, 0 < r ∧ ∀ x ∈ disk n r, rimCutoff n hR x = 0 := by
  refine ⟨R/4,by positivity,fun x hx => ?_⟩
  exact sub_eq_zero.mpr ((rimBump n hR).one_of_mem_closedBall hx).symm

theorem rim_cut_regular (hr : RangeCondition R α) (m : ℕ)
    (hv : ∀ z, z ≠ 0 → localRegular α m v z) (x : E n) :
    localRegular α m (fun z => rimCutoff n hr.pos z * v z) x := by
  by_cases hx : x = 0
  · subst x
    obtain ⟨r,hp,hz⟩ := rimCutoff_zero (n:=n) hr.pos
    refine ⟨r,⟨hp,hr.low,hr.high⟩,
      (regular_smooth (f:=fun _ => (0:ℝ)) hr.high.le (fun _ _ => contDiffAt_const) m).congr ?_⟩
    intro z h
    simp [shift,hz _ h]
  obtain ⟨r,hp,hv'⟩ := hv x hx
  have hh : Regular r α m (shift x (rimCutoff n hr.pos)) :=
    regular_smooth hr.high.le (fun _ _ => shift_cd (rimCutoff_smooth n hr.pos).contDiffAt) _
  exact ⟨r,hp,hh.mul hv' hr.low⟩

theorem T_solve (hn : 2 ≤ n) (hr : RangeCondition R α) (hf : Regular R α 1 f) :
    ∃ u, Regular R α 3 u ∧ C3 R u ∧ ∀ z, ‖z‖ = R → T R u z = f z := by
  obtain ⟨v,hv,he,hv'⟩ := radial_local_solve hn hr hf.holds
  let u := fun z => rimCutoff n hr.pos z * v z
  have hloc : ∀ x, localRegular α 3 u x :=
    rim_cut_regular hr 3 (fun _ hx => radial_three (by omega) hr hf hv he hx)
  have hc : C3 R u := fun _ _ => by simpa using (hloc _).cd
  refine ⟨u,regular_local hloc R,hc,fun z hz => ?_⟩
  have hne : z ≠ 0 := norm_pos_iff.mp (by rw [hz]; exact hr.pos)
  have hu (x : E n) (hx : ‖x‖ = R) : u x = v x := by simp [u,rimCutoff_one hr.pos hx]
  have hproj : onRays R u =ᶠ[𝓝 z] v := by
    filter_upwards [eventually_ne_nhds hne] with x hx
    exact (hu _ (project_norm hr.pos hx)).trans (congrFun hv' x).symm
  have hl : lap (onRays R u) z = lap v z := by
    simp only [lap,D2,hproj.fderiv.fderiv_eq]
  rw [onRays_lap_rim hr.pos hc.c2 hz,he _ hne,hu z hz] at hl
  simp only [radialCoeff,hz,div_self hr.pos.ne',one_pow,one_mul,
    onRays,Function.comp_apply,project_eq hr.pos hz] at hl
  exact add_right_cancel hl

end CapillaryLp.DiskSpace.LLN
