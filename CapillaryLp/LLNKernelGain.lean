import CapillaryLp.LLNKernelBarrier
import CapillaryLp.LLNKernelSchauder

/-! # The estimates with a large parameter -/
noncomputable section

open Set Metric Filter Topology TauCeti
open scoped NNReal RealInnerProductSpace ContDiff Matrix.Norms.Elementwise

namespace CapillaryLp.DiskSpace.LLN

open HolderModel

variable {ι : Type} {n m : ℕ} {R : ℝ} {α : ℝ≥0}
    {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]

namespace Kernel

variable {F : ι → E n → X} {s a b c : ι → ℝ}
    {U Y G : ι → E n → ℝ} {A : ι → E n → DualMat n}


structure Scale (α : ℝ≥0) (s p : ι → ℝ) : Prop where
  ge : ∀ i, 1 ≤ s i
  eq : ∀ i, p i = s i ^ (α:ℝ)
  le : ∀ i, p i ^ 32 ≤ s i

variable {p : ι → ℝ}

theorem Scale.one (h : Scale α s p) (i : ι) : 1 ≤ p i :=
  (h.eq i).symm ▸ Real.one_le_rpow (h.ge i) α.coe_nonneg

theorem Scale.pos (h : Scale α s p) (i : ι) : 0 < p i := one_pos.trans_le (h.one i)

theorem Scale.powers (h : Scale α s p) (i : ι) {j k : ℕ} (hj : j ≤ k) :
    p i ^ j ≤ p i ^ k := pow_le_pow_right₀ (h.one i) hj

theorem Scale.small (h : Scale α s p) (i : ι) {j : ℕ} (hj : j ≤ 32) :
    p i ^ j ≤ s i := (h.powers _ hj).trans (h.le _)

theorem reg_scale [FiniteDimensional ℝ X] (h : UniformRegular R α m F)
    (hc : ∀ i, |c i| ≤ 1) : UniformRegular R α m (fun i => c i • F i) := by
  induction m generalizing X with
  | zero =>
    have hh : Uniform α (fun i (_ : E n) => c i) (disk n R) :=
      ⟨0,1,fun i => ⟨HolderOnWith.of_dist_le (by simp),fun _ _ => by simpa using hc i⟩⟩
    exact (hh.prod h.uniform).map (P:=fun z => z.1 • z.2) (by fun_prop)
  | succ m ih =>
    obtain ⟨h,L,hL,hd⟩ := h
    have hh : Uniform α (fun i (_ : E n) => c i) (disk n R) :=
      ⟨0,1,fun i => ⟨HolderOnWith.of_dist_le (by simp),fun _ _ => by simpa using hc i⟩⟩
    refine ⟨(hh.prod h).map (P:=fun z => z.1 • z.2) (by fun_prop),_,ih hL,?_⟩
    exact fun i x hx => (hd i x hx).const_smul _

private theorem scale_d {u : E n → ℝ} (hu : C2 R u) (c : ℝ) :
    C2 R (c • u) := fun x hx => contDiffAt_const.smul (hu x hx)

theorem gain_two (hr : RangeCondition R α) (h : Scale α s p)
    (hu : ∀ i, C4 R (U i)) (hU : UniformRegular R α 3 U) (hu₀ : Bound R s U) :
    UniformRegular R α 2 (fun i => p i ^ 5 • U i) := by
  have hc := fun i => (hu i).c3.c2
  have hd := uniform_D hr hc hU
  have h₂ := uniform_D2 hr hc hU
  have h₃ := uniform_D3 hr (fun i => (hu i).c3) hU
  have hd₀ := bound_uniform h₃.uniform
  have hv : Bound R (fun i => p i ^ 12) (fun i => fderiv ℝ (U i)) := by
    refine hu₀.gradient (bound_uniform h₂.uniform) hr.pos hc
      (fun i => pow_pos (h.pos i) _) (fun i => h.small i (by decide)) ?_
    intro i
    rw [← pow_mul,mul_one]
    exact h.small i (by decide)
  have hw : Bound R (fun i => p i ^ 6) (fun i => D2 (U i)) := by
    refine hv.gradient hd₀ hr.pos (fun i x hx =>
      ((hu i).c3 x hx).fderiv_right (m:=2) (by norm_num))
      (fun i => pow_pos (h.pos i) _) (fun i => h.powers i (by decide)) ?_
    intro i
    rw [← pow_mul,mul_one]
  have hp (i : ι) : 0 ≤ p i ^ 5 := (pow_pos (h.pos i) _).le
  have he (i : ι) : p i ^ 5 * s i ^ (α:ℝ) ≤ s i := by
    rw [← h.eq i,← pow_succ]
    exact h.small i (by decide)
  have ht (i : ι) : p i ^ 5 * s i ^ (α:ℝ) ≤ s i * 1 := by rw [mul_one]; exact he i
  have h₀ := hu₀.holder (bound_uniform hd.uniform) hr.high.le h.ge (fun _ => one_pos)
    (fun i _ hx => (hc i).diff hx) hp he ht
  have h₁ := hv.holder (bound_uniform h₂.uniform) hr.high.le h.ge (fun _ => one_pos)
    (fun i _ hx => (hc i).diffD hx) hp
    (fun i => by rw [← h.eq i,← pow_succ]; exact h.powers i (by decide)) ht
  have h₂' := hw.holder hd₀ hr.high.le h.ge (fun _ => one_pos)
    (fun i _ hx => (cd3_D2 ((hu i).c3 _ hx)).differentiableAt one_ne_zero) hp
    (fun i => by rw [← h.eq i,← pow_succ]) ht
  exact RobinProblem.regular_two (fun i => scale_d (hc i) _) h₀
    (h₁.congr fun i x hx => (fderiv_const_smul ((hc i).diff hx) _).symm)
    (h₂'.congr fun i x hx => (D2_smul (hc i _ hx) _).symm)


private theorem neumann_two (hn : 2 ≤ n) (hr : RangeCondition R α)
    (h : Scale α s p) (hu : ∀ i, C2 R (Y i)) (he : ∀ i, EvenOn R (Y i))
    (hY : UniformRegular R α 1 Y)
    (h₀ : Bound R (fun i => s i * p i ^ 5) Y)
    (hf : UniformRegular R α 0 (fun i x => lap (Y i) x - s i ^ 2 * Y i x))
    (hg : UniformRegular R α 1 G)
    (hb : ∀ i x, ‖x‖ = R → fderiv ℝ (Y i) x (outward R x) = G i x) :
    UniformRegular R α 2 (fun i => (p i ^ 3 / s i) • Y i) := by
  let c (i : ι) := p i ^ 3 / s i
  have hc (i : ι) : |c i| ≤ 1 := by
    have := h.pos i
    have hs := one_pos.trans_le (h.ge i)
    unfold c
    rw [abs_of_pos (by positivity)]
    exact (div_le_one hs).mpr (h.small i (by decide))
  have hd := bound_uniform (uniform_D hr hu hY).uniform
  have hu₀ : Uniform α (fun i => (s i * p i ^ 3) • Y i) (disk n R) := by
    refine h₀.holder hd hr.high.le (s:=fun i => s i^2)
      (fun i => one_le_pow₀ (h.ge i)) (fun _ => one_pos) (fun i _ hx => (hu i).diff hx)
      (fun i => mul_nonneg (one_pos.trans_le (h.ge i)).le (pow_pos (h.pos i) _).le) ?_ ?_
    · intro i
      rw [← Real.rpow_natCast_mul (one_pos.trans_le (h.ge i)).le,
        mul_comm (↑(2:ℕ) : ℝ),Real.rpow_mul_natCast (one_pos.trans_le (h.ge i)).le,← h.eq i]
      exact le_of_eq (by ring)
    · intro i
      rw [← Real.rpow_natCast_mul (one_pos.trans_le (h.ge i)).le,
        mul_comm (↑(2:ℕ) : ℝ),Real.rpow_mul_natCast (one_pos.trans_le (h.ge i)).le,← h.eq i,
        mul_assoc,← pow_add,mul_one,sq (s i)]
      exact mul_le_mul_of_nonneg_left (h.small i (by decide)) (one_pos.trans_le (h.ge i)).le
  have h₁ := reg_scale hf hc
  have h₂ := reg_scale ((hg.prod hY).post (P:=fun z => z.1 + z.2)
    (contDiff_fst.add contDiff_snd)) hc
  refine robin_estimate hn hr (fun i => scale_d (hu i) _)
    (fun i x hx => by simp only [Pi.smul_apply,he i _ hx]) ?_ h₂ ?_
  · refine (h₁.uniform.add hu₀).congr fun i x hx => ?_
    dsimp only
    rw [RobinProblem.S₁_smul _ (hu i _ hx)]
    simp only [Pi.smul_apply,smul_eq_mul,c,S₁]
    have := one_pos.trans_le (h.ge i)
    field_simp
    ring
  · intro i x hx
    rw [RobinProblem.S₂_smul _ _ (hu i _ (mem_disk.mpr hx.le)),S₂,hb i x hx]
    rfl

theorem neumann_gain (hn : 2 ≤ n) (hr : RangeCondition R α)
    (h : Scale α s p) (hu : ∀ i, C2 R (Y i)) (he : ∀ i, EvenOn R (Y i))
    (hY : UniformRegular R α 1 Y)
    (hf : UniformRegular R α 0 (fun i x => lap (Y i) x - s i ^ 2 * Y i x))
    (hg : UniformRegular R α 1 G)
    (hgs : Bound R (fun i => p i ^ 5) G)
    (hb : ∀ i x, ‖x‖ = R → fderiv ℝ (Y i) x (outward R x) = G i x) :
    UniformRegular R α 1 (fun i => p i • Y i) := by
  have hs (i : ι) := one_pos.trans_le (h.ge i)
  have hc (i : ι) := div_pos (pow_pos (h.pos i) 3) (hs i)
  have h₀ := neumann_bound hr.pos h.ge (fun i => pow_pos (h.pos i) 5)
    (fun i => h.small i (by decide)) hu (bound_uniform hf.uniform) hgs hb
  have h₂ := neumann_two hn hr h hu he hY h₀ hf hg hb
  have h₂' : Bound R (fun i => p i ^ 3 / s i) (fun i => D2 (Y i)) := by
    refine bound_scale (α:=α) ?_
    exact (uniform_D2 hr (fun i => scale_d (hu i) _) h₂).uniform.congr
      (fun i _ hx => D2_smul (hu i _ hx) _)
  have h₁ : Bound R (fun i => p i ^ 4) (fun i => fderiv ℝ (Y i)) := by
    refine h₀.gradient h₂' hr.pos hu (fun i => pow_pos (h.pos i) _) ?_ ?_
    · intro i
      exact (h.powers _ (by decide : 4 ≤ 5)).trans
        (le_mul_of_one_le_left (pow_pos (h.pos i) _).le (h.ge i))
    · intro i
      have := hs i
      field_simp
      exact le_of_eq (by ring)
  have hv : Uniform α (fun i => p i • Y i) (disk n R) := by
    refine h₀.holder h₁ hr.high.le h.ge (fun i => pow_pos (h.pos i) _)
      (fun i _ hx => (hu i).diff hx) (fun i => (h.pos i).le) ?_ ?_
    · intro i
      rw [← h.eq i,← sq]
      exact (h.powers _ (by decide : 2 ≤ 5)).trans
        (le_mul_of_one_le_left (pow_pos (h.pos i) _).le (h.ge i))
    · intro i
      rw [← h.eq i,← sq]
      exact (h.powers _ (by decide : 2 ≤ 4)).trans
        (le_mul_of_one_le_left (pow_pos (h.pos i) _).le (h.ge i))
  have hd : Uniform α (fun i => p i • fderiv ℝ (Y i)) (disk n R) := by
    refine h₁.holder h₂' hr.high.le h.ge hc (fun i _ hx => (hu i).diffD hx)
      (fun i => (h.pos i).le) ?_ ?_
    · intro i
      rw [← h.eq i,← sq]
      exact h.powers _ (by decide)
    · intro i
      rw [← h.eq i,← sq,mul_div_cancel₀ _ (hs i).ne']
      exact h.powers _ (by decide)
  exact ⟨hv,_,hd,fun i _ hx => ((hu i).diff hx).hasFDerivAt.hasFDerivWithinAt.const_smul _⟩

end Kernel

end CapillaryLp.DiskSpace.LLN
