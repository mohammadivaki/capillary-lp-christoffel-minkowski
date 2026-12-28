import CapillaryLp.LLNSphereQuotients

/-! # Local Hölder regularity on translated balls -/

noncomputable section

open Set Metric Filter Topology
open scoped NNReal RealInnerProductSpace ContDiff Matrix.Norms.Elementwise

namespace CapillaryLp.DiskSpace.LLN

variable {n : ℕ} {R N : ℝ} {u v y h : E n → ℝ} {x a : E n}
    {A : E n → DualMat n} {β : E n → E n}

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {α : ℝ≥0} {f : E n → X} {r : ℝ} {m : ℕ}

def localRegular (α : ℝ≥0) (m : ℕ) (f : E n → X) (x : E n) : Prop :=
  ∃ r, RangeCondition r α ∧ Regular r α m (shift x f)

theorem localRegular.cd (hf : localRegular α m f x) : ContDiffAt ℝ m f x := by
  obtain ⟨_,hr,hh⟩ := hf
  exact shift_regular_cd hr hh

theorem localRegular.holder (hf : localRegular α m f x) :
    ∃ r, 0 < r ∧ Holds α f (ball x r) := by
  obtain ⟨r,hr,hg⟩ := hf
  obtain ⟨K,hK⟩ := hg.holds
  refine ⟨r,hr.pos,K,HolderOnWith.of_dist_le (fun z hz y hy => ?_)⟩
  have hm (a : E n) (ha : a ∈ ball x r) : a - x ∈ disk n r :=
    mem_disk.mpr (by rw [← dist_eq_norm]; exact (mem_ball.mp ha).le)
  simpa only [shift,sub_add_cancel,dist_sub_right] using hK.dist_le (hm z hz) (hm y hy)

theorem holder_from_local {Z W : Type} [NormedAddCommGroup Z] [NormedAddCommGroup W]
    {f : Z → W} {A : Set Z} (ha : IsCompact A) (hc : Continuous f)
    (hs : ∀ x, ∃ r, 0 < r ∧ Holds α f (ball x r)) : Holds α f A := by
  let S (K : ℝ≥0) := {p : Z × Z |
    dist (f p.1) (f p.2) ≤ K * dist p.1 p.2 ^ (α:ℝ)}
  have hmono : Monotone S := by
    intro K L h p hp
    exact le_trans hp (mul_le_mul_of_nonneg_right (NNReal.coe_le_coe.mpr h) (by positivity))
  have hd : Directed (· ⊆ ·) (fun K => interior (S K)) := fun i j =>
    ⟨max i j,interior_mono (hmono (le_max_left _ _)),interior_mono (hmono (le_max_right _ _))⟩
  have hcover : A ×ˢ A ⊆ ⋃ K, interior (S K) := by
    rintro ⟨x,y⟩ _
    rw [mem_iUnion]
    by_cases h : x = y
    · subst y
      obtain ⟨r,hr,K,hK⟩ := hs x
      refine ⟨K,mem_interior_iff_mem_nhds.mpr ?_⟩
      filter_upwards [prod_mem_nhds (ball_mem_nhds x hr) (ball_mem_nhds x hr)] with p hp
      exact hK.dist_le hp.1 hp.2
    · have hp := Real.rpow_pos_of_pos (dist_pos.mpr h) (α:ℝ)
      let K := ((dist (f x) (f y) + 1) / dist x y ^ (α:ℝ)).toNNReal
      refine ⟨K,mem_interior_iff_mem_nhds.mpr ?_⟩
      have hh : dist (f x) (f y) < K * dist x y ^ (α:ℝ) := by
        rw [← div_lt_iff₀ hp]
        exact (div_lt_div_of_pos_right (lt_add_one _) hp).trans_le (Real.le_coe_toNNReal _)
      have hl : Continuous (fun p : Z × Z => dist (f p.1) (f p.2)) := by fun_prop
      have hg : Continuous (fun p : Z × Z => (K:ℝ) * dist p.1 p.2 ^ (α:ℝ)) :=
        continuous_const.mul ((continuous_fst.dist continuous_snd).rpow_const
          (fun _ => Or.inr α.coe_nonneg))
      exact ((hl.continuousAt (x:=(x,y))).eventually_lt hg.continuousAt hh).mono
        fun _ h => h.le
  obtain ⟨K,hK⟩ := ((ha).prod (ha)).elim_directed_cover _
    (fun _ => isOpen_interior) hcover hd
  exact ⟨K,HolderOnWith.of_dist_le (fun x hx y hy => interior_subset (hK (a:=(x,y)) ⟨hx,hy⟩))⟩

theorem holds_local (hs : ∀ x, localRegular α m f x) (R : ℝ) :
    Holds α f (disk n R) :=
  holder_from_local (disk_compact n R)
    (continuous_iff_continuousAt.mpr fun x => (hs x).cd.continuousAt)
    (fun x => (hs x).holder)

theorem regular_local (hs : ∀ x, localRegular α m f x) (R : ℝ) : Regular R α m f := by
  induction m generalizing X with
  | zero => exact holds_local hs R
  | succ m ih =>
    have hd (x : E n) : DifferentiableAt ℝ f x := (hs x).cd.differentiableAt (by simp)
    refine ⟨holds_local hs R,fderiv ℝ f,ih ?_,fun x _ => (hd x).hasFDerivAt.hasFDerivWithinAt⟩
    intro x
    obtain ⟨r,hr,hf⟩ := hs x
    have hg : Differentiable ℝ (shift x f) := fun z =>
      (hd (z+x)).comp z (differentiableAt_id.add (differentiableAt_const x))
    exact ⟨r,hr,(hf.diff hr.pos (fun _ _ => hg _)).congr (fun _ _ => shift_D (hd _))⟩

theorem regular_compose (hf : Regular R α m f) (hr : RangeCondition r α)
    {G : E n → E n} (hg : Smooth r G) (hm : MapsTo G (disk n r) (disk n R)) :
    Regular r α m (fun x => f (G x)) := by
  obtain ⟨K,hK⟩ := compact_lipschitz (disk_compact n r) (f:=G)
    (fun _ hx => (hg _ hx).of_le (by simp))
  induction m generalizing X with
  | zero => exact hf.holds.pre hK hm
  | succ m ih =>
    obtain ⟨hb,D,hD,hd⟩ := hf
    have ht := ((ih hD).prod (regular_smooth hr.high.le (smooth_d hg) m)).map
      (P:=fun p => p.1.comp p.2) hr.low (contDiff_fst.clm_comp contDiff_snd)
    exact ⟨hb.pre hK hm,_,ht,fun x hx => (hd _ (hm hx)).comp x
      ((hg _ hx).differentiableAt (by simp)).hasFDerivAt.hasFDerivWithinAt hm⟩

theorem regular_shrink (hf : Regular R α m f) (hr : RangeCondition r α) (hle : r ≤ R) :
    Regular r α m f :=
  regular_compose hf hr (G:=id) (fun _ _ => contDiffAt_id)
    (fun _ hx => closedBall_subset_closedBall hle hx)

end CapillaryLp.DiskSpace.LLN
