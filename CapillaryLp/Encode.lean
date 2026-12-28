import CapillaryLp.Shift

/-! # A function with zero boundary values and a Hölder continuous Hessian -/
noncomputable section

open Set Metric Filter Topology TauCeti
open scoped NNReal RealInnerProductSpace ContDiff

namespace CapillaryLp.DiskSpace.Interior

variable {n : ℕ} {R r : ℝ} {α β : ℝ≥0} {x y : E n}

open CkHolderSpaceOn

theorem encode_exists {f : E n → ℝ} (hr : 0 < r) (hb : β ≤ α)
    (hf : ContDiff ℝ 2 f) (hh : Holds α (D2 f) (disk n r))
    (hz : ∀ x, ‖x‖ = r → f x = 0) :
    ∃ z : ZeroData n r β, ∀ p : subball n r, f p = z.val p := by
  obtain ⟨K,hK⟩ := hh
  have hc : ContDiffOn ℝ ((2:ℕ) : WithTop ℕ∞) f (subball n r) := by
    simpa using hf.contDiffOn (s:=(subball n r : Set (E n)))
  have hbdd (i : ℕ) (hi : i ≤ 2) : ∃ C, ∀ p : subball n r, ‖iteratedFDeriv ℝ i f p‖ ≤ C := by
    obtain ⟨C,hC⟩ := (disk_compact n r).exists_bound_of_continuousOn
      (hf.continuous_iteratedFDeriv (m:=i) (by exact_mod_cast hi)).continuousOn
    exact ⟨C,fun p => hC _ (subball_mem p)⟩
  have hd : MemHolder α (fun p : subball n r => iteratedFDeriv ℝ 2 f p) := by
    refine ⟨K,holderOnWith_univ.mp (HolderOnWith.of_dist_le fun p _ q _ => ?_)⟩
    rw [iterated_two_dist,Subtype.dist_eq]
    exact hK.dist_le (subball_mem p) (subball_mem q)
  let v : CkHolderSpaceOn 2 β (subball n r) ℝ :=
    CkHolderSpaceOn.inclusionL hb (ofContDiffOn f hc hbdd hd)
  have he (p : subball n r) : f p = v p := by simp [v]
  have hv : v ∈ vanishingOnFrontierSubmodule 2 β (subball n r) ℝ := by
    rw [mem_vanishingOnFrontierSubmodule_iff]
    intro x hx
    have hx' : ‖x‖ = r := by
      change x ∈ frontier (ball 0 r) at hx
      rwa [frontier_ball _ hr.ne',mem_sphere_zero_iff_norm] at hx
    have ht := hf.continuous.continuousAt.tendsto (x:=x)
    rw [hz x hx'] at ht
    refine (ht.mono_left nhdsWithin_le_nhds).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with y hy
    rw [v.extend_apply_of_mem hy]
    exact he ⟨_,hy⟩
  exact ⟨⟨v,hv⟩,he⟩

theorem D2_sub {u f : E n → ℝ} (hu : ContDiffAt ℝ 2 u x) (hf : ContDiffAt ℝ 2 f x) :
    D2 (u-f) x = D2 u x - D2 f x := by
  have hh : ContDiffAt ℝ 2 ((-1:ℝ) • f) x := contDiffAt_const.smul hf
  have hi := D2_add hu hh
  rw [D2_smul hf] at hi
  simpa [sub_eq_add_neg] using hi

theorem translated_D2 {f : E n → ℝ} (hf : ContDiff ℝ 2 f) (x y : E n) :
    D2 (fun z => f (z+y)) x = D2 f (x+y) := by
  have he : fderiv ℝ (fun z => f (z+y)) = fun z => fderiv ℝ f (z+y) := by
    funext z
    exact (((hf.differentiable (by simp) _).hasFDerivAt).comp z
      ((hasFDerivAt_id z).add_const y)).fderiv
  unfold D2
  rw [he]
  exact ((cd2_diffD (hf.contDiffAt (x:=x+y))).hasFDerivAt.comp x
    ((hasFDerivAt_id x).add_const y)).fderiv

theorem shift_encode {u f : E n → ℝ} (hu : ContDiff ℝ 2 u) (hf : ContDiff ℝ ∞ f)
    (hr : 0 < r) (ha : α ≤ 1) (hb : β ≤ α) (hh : Holds α (D2 u) (disk n R))
    (hy : ‖y‖ < R-r) (he : ∀ x, ‖x‖ = r → u (x+y) = f (x+y)) :
    ∃ z : ZeroData n r β, ∀ p : subball n r, encode (hb.trans ha) z p =
      (0,u (p.val+y)-f (p.val+y),D2 u (p.val+y)-D2 f (p.val+y)) := by
  have hf' := hf.of_le (by simp : (2:WithTop ℕ∞) ≤ ∞)
  let v (x : E n) := u (x+y) - f (x+y)
  have hl : ContDiff ℝ 2 (fun x : E n => x+y) := contDiff_id.add contDiff_const
  have hc : ContDiff ℝ 2 v := (hu.comp hl).sub (hf'.comp hl)
  have hd (x : E n) : D2 v x = D2 u (x+y) - D2 f (x+y) := by
    rw [show v = (fun z => u (z+y)) - (fun z => f (z+y)) from rfl,
      D2_sub (u:=fun z => u (z+y)) (f:=fun z => f (z+y)) (hu.comp hl).contDiffAt (hf'.comp hl).contDiffAt,translated_D2 hu,translated_D2 hf']
  have hl' : LipschitzOnWith 1 (fun z => z+y) (disk n r) :=
    (LipschitzWith.of_dist_le_mul fun _ _ => by simp).lipschitzOnWith
  have hh' := hh.pre hl' (fun _ hx => shift_mem hy hx)
  have ha' : Holds α (fun x => D2 f (x+y)) (disk n r) :=
    holds_c1 ha (disk_compact _ _) fun _ _ => (cd3_D2 (hf.of_le (by simp)).contDiffAt).comp _
      (hl.of_le (by norm_num : (1:WithTop ℕ∞) ≤ 2)).contDiffAt
  have hv : Holds α (D2 v) (disk n r) :=
    ((hh'.prod ha').clm (ContinuousLinearMap.fst ℝ _ _ - ContinuousLinearMap.snd ℝ _ _)).congr
      fun x _ => (hd x).symm
  obtain ⟨z,hz⟩ := encode_exists hr hb hc hv (fun x hx => sub_eq_zero.mpr (he x hx))
  exact ⟨z,fun p => by rw [encode_eq _ z hz,hd]⟩

end CapillaryLp.DiskSpace.Interior

