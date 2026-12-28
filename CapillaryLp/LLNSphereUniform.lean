import CapillaryLp.LLNSphereResolvent

/-! # Uniform Hölder estimates by localization -/

noncomputable section

open Set Metric Filter Topology
open scoped NNReal RealInnerProductSpace ContDiff Matrix.Norms.Elementwise

namespace CapillaryLp.DiskSpace.LLN

variable {n : ℕ} {R N : ℝ} {u v y h : E n → ℝ} {x a : E n}
    {A : E n → DualMat n} {β : E n → E n}

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {α : ℝ≥0} {F : ℕ → E n → X} {r : ℝ} {m : ℕ}

def localUniform (α : ℝ≥0) (m : ℕ) (F : ℕ → E n → X) (x : E n) : Prop :=
  ∃ r, RangeCondition r α ∧ UniformRegular r α m (fun i => shift x (F i))

theorem localUniform.cd (hf : localUniform α m F x) (i : ℕ) : ContDiffAt ℝ m (F i) x := by
  obtain ⟨_,hr,hh⟩ := hf
  exact shift_regular_cd hr (hh.regular i)

theorem localUniform.holder (hf : localUniform α m F x) :
    ∃ r, 0 < r ∧ Uniform α F (ball x r) := by
  obtain ⟨r,hr,hg⟩ := hf
  obtain ⟨K,L,hK⟩ := hg.uniform
  have hm (a : E n) (ha : a ∈ ball x r) : a - x ∈ disk n r :=
    mem_disk.mpr (by rw [← dist_eq_norm]; exact (mem_ball.mp ha).le)
  refine ⟨r,hr.pos,K,L,fun j => ⟨HolderOnWith.of_dist_le (fun z hz y hy => ?_),?_⟩⟩
  · simpa only [shift,sub_add_cancel,dist_sub_right] using (hK j).1.dist_le (hm z hz) (hm y hy)
  · intro z hz
    simpa only [shift,sub_add_cancel] using (hK j).2 _ (hm z hz)

theorem uniform_from_local {Z W : Type} [NormedAddCommGroup Z] [NormedAddCommGroup W]
    {f : ℕ → Z → W} {A : Set Z} (ha : IsCompact A)
    (hs : ∀ x, ∃ r, 0 < r ∧ Uniform α f (ball x r)) : Uniform α f A := by
  let S (K : ℝ≥0) := {p : Z × Z | ∀ i, ‖f i p.1‖ ≤ K ∧
    dist (f i p.1) (f i p.2) ≤ K * dist p.1 p.2 ^ (α:ℝ)}
  have hmono : Monotone S := by
    intro K L h p hp i
    exact ⟨(hp i).1.trans (NNReal.coe_le_coe.mpr h),le_trans (hp i).2
      (mul_le_mul_of_nonneg_right (NNReal.coe_le_coe.mpr h) (by positivity))⟩
  have hd : Directed (· ⊆ ·) (fun K => interior (S K)) := fun i j =>
    ⟨max i j,interior_mono (hmono (le_max_left _ _)),interior_mono (hmono (le_max_right _ _))⟩
  have hcover : A ×ˢ A ⊆ ⋃ K, interior (S K) := by
    rintro ⟨x,y⟩ _
    rw [mem_iUnion]
    obtain ⟨r,hr,K,M,hK⟩ := hs x
    by_cases h : x = y
    · subst y
      refine ⟨max K M,mem_interior_iff_mem_nhds.mpr ?_⟩
      filter_upwards [prod_mem_nhds (ball_mem_nhds x hr) (ball_mem_nhds x hr)] with p hp
      intro i
      exact ⟨((hK i).2 _ hp.1).trans (NNReal.coe_le_coe.mpr (le_max_right _ _)),
        ((hK i).1.mono_const (le_max_left K M)).dist_le hp.1 hp.2⟩
    · obtain ⟨s,hs',_,N,hN⟩ := hs y
      have hp := Real.rpow_pos_of_pos (dist_pos.mpr h) (α:ℝ)
      let C := (((M:ℝ) + N + 1) / dist x y ^ (α:ℝ)).toNNReal
      refine ⟨max C M,mem_interior_iff_mem_nhds.mpr ?_⟩
      have hh : (M:ℝ) + N < (max C M:ℝ≥0) * dist x y ^ (α:ℝ) := by
        rw [← div_lt_iff₀ hp]
        exact (div_lt_div_of_pos_right (lt_add_one _) hp).trans_le
          ((Real.le_coe_toNNReal _).trans (NNReal.coe_le_coe.mpr (le_max_left C M)))
      have hg : Continuous (fun p : Z × Z => ((max C M:ℝ≥0):ℝ) * dist p.1 p.2 ^ (α:ℝ)) :=
        continuous_const.mul ((continuous_fst.dist continuous_snd).rpow_const
          (fun _ => Or.inr α.coe_nonneg))
      filter_upwards [prod_mem_nhds (ball_mem_nhds x hr) (ball_mem_nhds y hs'),
        (hg.continuousAt (x:=(x,y))).eventually (lt_mem_nhds hh)] with p h₁ h₂
      intro i
      exact ⟨((hK i).2 _ h₁.1).trans (NNReal.coe_le_coe.mpr (le_max_right _ _)),
        (dist_le_norm_add_norm _ _).trans ((add_le_add ((hK i).2 _ h₁.1)
          ((hN i).2 _ h₁.2)).trans (le_of_lt h₂))⟩
  obtain ⟨K,hK⟩ := (ha.prod ha).elim_directed_cover _ (fun _ => isOpen_interior) hcover hd
  have he (x : Z) (hx : x ∈ A) (y : Z) (hy : y ∈ A) : (x,y) ∈ S K :=
    interior_subset (hK ⟨hx,hy⟩)
  exact ⟨K,K,fun i => ⟨HolderOnWith.of_dist_le (fun x hx y hy => (he x hx y hy i).2),
    fun x hx => (he x hx x hx i).1⟩⟩

theorem uniform_regular_local (hs : ∀ x, localUniform α m F x) (R : ℝ) :
    UniformRegular R α m F := by
  induction m generalizing X with
  | zero => exact uniform_from_local (disk_compact n R) (fun x => (hs x).holder)
  | succ m ih =>
    have hd (i : ℕ) (x : E n) : DifferentiableAt ℝ (F i) x :=
      ((hs x).cd i).differentiableAt (by simp)
    refine ⟨uniform_from_local (disk_compact n R) (fun x => (hs x).holder),
      fun i => fderiv ℝ (F i),ih ?_,fun i x _ => (hd i x).hasFDerivAt.hasFDerivWithinAt⟩
    intro x
    obtain ⟨r,hr,hf⟩ := hs x
    have hg (i : ℕ) : Differentiable ℝ (shift x (F i)) := fun z =>
      (hd i (z+x)).comp z (differentiableAt_id.add (differentiableAt_const x))
    exact ⟨r,hr,(hf.diff hr.pos (fun i _ _ => hg i _)).congr (fun i _ _ => shift_D (hd i _))⟩

theorem sphere_resolvent_estimate {s : ℕ → ℝ} {F G : ℕ → E n → ℝ}
    (hn : 0 < n) (hr : RangeCondition R α) (hs : ∀ i, 1 ≤ s i)
    (hu : ∀ i, C3 R (G i)) (hf : UniformRegular R α 0 F)
    (he : ∀ i x, ‖x‖ = R → tangentialLap R (G i) x - (s i)^2 * G i x = F i x) :
    ∃ H, UniformRegular R α 2 H ∧ ∀ i x, ‖x‖ = R → H i x = G i x := by
  let H (i : ℕ) (z : E n) := rimCutoff n hr.pos z * onRays R (G i) z
  refine ⟨H,uniform_regular_local ?_ R,fun i x hx => ?_⟩
  · intro x
    by_cases hx : x = 0
    · subst x
      obtain ⟨r,hp,hz⟩ := rimCutoff_zero (n:=n) hr.pos
      have ht : UniformRegular r α 2 (fun _ : ℕ => fun _ : E n => (0:ℝ)) :=
        UniformRegular.fixed (regular_smooth hr.high.le (fun _ _ => contDiffAt_const) _) hr.low
      refine ⟨r,⟨hp,hr.low,hr.high⟩,ht.congr ?_⟩
      intro i z h
      simp [shift,H,hz _ h]
    obtain ⟨r,hp,hv⟩ :=
      uniform_resolvent_local hn hr hs (fun i => (hu i).c2) hf.uniform he hx
    have hh : UniformRegular r α 2 (fun _ : ℕ => shift x (rimCutoff n hr.pos)) :=
      UniformRegular.fixed (regular_smooth hr.high.le
        (fun _ _ => shift_cd (rimCutoff_smooth n hr.pos).contDiffAt) _) hr.low
    exact ⟨r,hp,(hh.prod hv).post (P:=fun z : ℝ × ℝ => z.1 * z.2) (by fun_prop)⟩
  · simp [H,rimCutoff_one hr.pos hx,onRays,project_eq hr.pos hx]

end CapillaryLp.DiskSpace.LLN
