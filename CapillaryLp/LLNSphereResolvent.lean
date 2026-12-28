import CapillaryLp.LLNSphereRotations

/-! # The uniform resolvent bound in the Hölder norm on the sphere -/

noncomputable section

open Set Metric Filter Topology
open scoped NNReal RealInnerProductSpace ContDiff Matrix.Norms.Elementwise

namespace CapillaryLp.DiskSpace.LLN

variable {n : ℕ} {R N : ℝ} {u v y h : E n → ℝ} {x a : E n}
    {A : E n → DualMat n} {β : E n → E n}

variable {s : ℕ → ℝ} {F G : ℕ → E n → ℝ} {α : ℝ≥0} {t M : ℝ}

theorem resolvent_lower (hR : 0 < R) (hu : C2 R u) (ht : 0 ≤ t)
    (hb : ∀ z, ‖z‖ = R → tangentialLap R u z - t * u z ≤ M)
    (hx : ‖x‖ = R) : -M ≤ t * u x := by
  have hm : x ∈ sphere (0:E n) R := mem_sphere_zero_iff_norm.mpr hx
  obtain ⟨z,hz,hmin⟩ := (isCompact_sphere (0:E n) R).exists_isMinOn ⟨x,hm⟩
    (hu.cont.mono sphere_subset_closedBall)
  have hz' := mem_sphere_zero_iff_norm.mp hz
  have hh := tangentialLap_min hR hu hz' (fun y hy => hmin (mem_sphere_zero_iff_norm.mpr hy))
  exact (by linarith [hb z hz'] : -M ≤ t * u z).trans (mul_le_mul_of_nonneg_left (hmin hm) ht)

theorem resolvent_bound (hR : 0 < R) (hu : C2 R u) (ht : 0 ≤ t)
    (hb : ∀ z, ‖z‖ = R → |tangentialLap R u z - t * u z| ≤ M)
    (hx : ‖x‖ = R) : |t * u x| ≤ M := by
  have hn : C2 R (-u) := fun _ hz => (hu _ hz).neg
  have hh (z : E n) (hz : ‖z‖ = R) : tangentialLap R (-u) z - t * (-u) z ≤ M := by
    rw [tangentialLap_neg,Pi.neg_apply]
    linarith only [(abs_le.mp (hb z hz)).1]
  have hi := resolvent_lower hR hn ht hh hx
  rw [Pi.neg_apply,mul_neg,neg_le_neg_iff] at hi
  exact abs_le.mpr ⟨resolvent_lower hR hu ht (fun z hz => (abs_le.mp (hb z hz)).2) hx,hi⟩

theorem uniform_resolvent (hr : RangeCondition R α)
    (hu : ∀ i, C2 R (G i)) (hf : Uniform α F (disk n R))
    (he : ∀ i x, ‖x‖ = R → tangentialLap R (G i) x - (s i)^2 * G i x = F i x) :
    Uniform α (fun i z => (s i)^2 * G i z) (sphere 0 R) := by
  obtain ⟨C,hC⟩ := sphere_rotations n hr.pos
  obtain ⟨K,L,h⟩ := hf
  refine ⟨K * C^(α:ℝ),L,fun i => ⟨HolderOnWith.of_dist_le (fun z hz w hw => ?_),?_⟩⟩
  · have hz' := mem_sphere_zero_iff_norm.mp hz
    have hw' := mem_sphere_zero_iff_norm.mp hw
    obtain ⟨Q,hQ,hq,hb⟩ := hC z w hz' hw'
    let v := G i - G i ∘ Q
    have hv : C2 R v := fun x hx => (hu i _ hx).sub (hQ.reg (hu i) _ hx)
    have hd (x : E n) (hx : ‖x‖ = R) :
        |tangentialLap R v x - (s i)^2 * v x| ≤
          ((K * C^(α:ℝ) : ℝ≥0) : ℝ) * dist z w^(α:ℝ) := by
      have hm := mem_disk.mpr hx.le
      have ht : tangentialLap R v x - (s i)^2 * v x = F i x - F i (Q x) := by
        unfold v
        rw [tangentialLap_sub (hu i) (hQ.reg (hu i)) hm,
          tangentialLap_ortho R hQ (hu i _ (hQ.mem hm)),Pi.sub_apply,Function.comp_apply,
          ← he i x hx,← he i (Q x) ((hQ.norm x).trans hx)]
        ring
      rw [ht,← Real.dist_eq,dist_comm]
      apply ((h i).1.dist_le (hQ.mem hm) hm).trans
      rw [NNReal.coe_mul,NNReal.coe_rpow,mul_assoc,← Real.mul_rpow C.coe_nonneg dist_nonneg]
      gcongr
      exact hb x hx
    have hh := resolvent_bound hr.pos hv (sq_nonneg (s i)) hd hz'
    simpa only [Real.dist_eq,v,Pi.sub_apply,Function.comp_apply,hq,mul_sub] using hh
  · intro z hz
    have hz' := mem_sphere_zero_iff_norm.mp hz
    rw [Real.norm_eq_abs]
    apply resolvent_bound hr.pos (hu i) (sq_nonneg (s i)) _ hz'
    intro x hx
    rw [he i _ hx,← Real.norm_eq_abs]
    exact (h i).2 _ (mem_disk.mpr hx.le)

theorem uniform_resolvent_local (hn : 0 < n) (hr : RangeCondition R α) (hs : ∀ i, 1 ≤ s i)
    (hu : ∀ i, C2 R (G i)) (hf : Uniform α F (disk n R))
    (he : ∀ i x, ‖x‖ = R → tangentialLap R (G i) x - (s i)^2 * G i x = F i x)
    (hx : x ≠ 0) :
    ∃ r, RangeCondition r α ∧ UniformRegular r α 2 (fun i => shift x (onRays R (G i))) := by
  let r := ‖x‖/4
  have hp : 0 < r := div_pos (norm_pos_iff.mpr hx) (by norm_num)
  have h₀ : RangeCondition r α := ⟨hp,hr.low,hr.high⟩
  have hne (z : E n) (hz : z ∈ disk n (2*r)) : z+x ≠ 0 := by
    intro hg
    have hh := mem_disk.mp hz
    rw [eq_neg_of_add_eq_zero_left hg,norm_neg] at hh
    unfold r at hh
    linarith [norm_pos_iff.mpr hx]
  let V (j : ℕ) := shift x (onRays R (G j))
  let p := shift x (project R)
  have hproj (z : E n) (hz : z ∈ disk n (2*r)) : ‖p z‖ = R :=
    project_norm hr.pos (hne _ hz)
  have hv (j : ℕ) : C2 (2*r) (V j) := fun _ hz =>
    shift_cd (onRays_c2 hr.pos (hu j) (hne _ hz))
  have hU := uniform_resolvent hr hu hf he
  obtain ⟨K,hK⟩ := compact_lipschitz (f:=p) (disk_compact n (2*r))
    (fun z hz => (shift_cd (project_smooth R (hne _ hz))).of_le (by simp))
  have hF := hf.pre hK (fun _ hz => mem_disk.mpr (hproj _ hz).le)
  have hB := hU.pre hK (fun _ hz => mem_sphere_zero_iff_norm.mpr (hproj _ hz))
  have hc : Holds α (shift x (radialCoeff R)) (disk n (2*r)) :=
    holds_c1 hr.high.le (disk_compact _ _)
      (fun z hz => (shift_cd (radialCoeff_smooth R (hne _ hz))).of_le (by simp))
  have hL : Uniform α (fun j => lap (V j)) (disk n (2*r)) := by
    refine ((hc.uniform hr.low (disk_compact _ _)).mul (hF.add hB)).congr ?_
    intro j z hz
    have hg : T R (G j) (p z) + G j (p z) = F j (p z) + (s j)^2 * G j (p z) := by
      rw [T,← he j (p z) (hproj _ hz)]
      ring
    dsimp only [V]
    rw [shift_lap (onRays_c2 hr.pos (hu j) (hne _ hz)),
      onRays_lap hr.pos (hu j) (hne _ hz),← hg]
    rfl
  obtain ⟨_,L,hb⟩ := hB
  have hm (j : ℕ) (z : E n) (hz : z ∈ disk n (2*r)) : |V j z| ≤ L := by
    have hh := (hb j).2 _ hz
    rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (sq_nonneg _)] at hh
    have hi : 1 ≤ (s j)^2 := one_le_pow₀ (hs j)
    exact (le_mul_of_one_le_left (abs_nonneg _) hi).trans hh
  have hzero : Holds α (fun _ : E n => (0:ℝ)) (disk n (2*r)) :=
    ⟨0,HolderOnWith.of_dist_le (by simp)⟩
  obtain ⟨h₁,h₂,h₃⟩ := sphere_uniform hn h₀ hv hm hzero hL (fun _ _ _ => by simp)
  have hreg (j : ℕ) : C2 (r/2) (V j) :=
    fun _ hz => hv j _ (closedBall_subset_closedBall (by linarith : r/2 ≤ 2*r) hz)
  exact ⟨r/2,⟨half_pos hp,hr.low,hr.high⟩,h₁,_,⟨h₂,_,h₃,fun j _ hz =>
    ((hreg j).diffD hz).hasFDerivAt.hasFDerivWithinAt⟩,fun j _ hz =>
    ((hreg j).diff hz).hasFDerivAt.hasFDerivWithinAt⟩

end CapillaryLp.DiskSpace.LLN
