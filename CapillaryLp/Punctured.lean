import CapillaryLp.RadialRecovery

/-! # Smoothness up to the rim away from the pole -/
noncomputable section

open Set Metric Filter Topology TauCeti
open scoped NNReal RealInnerProductSpace ContDiff

namespace CapillaryLp.DiskSpace

variable {n : ℕ} {R : ℝ} {α β : ℝ≥0} {x y : E n}

open Matrix
open scoped Matrix.Norms.Elementwise

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] {m : ℕ} {s : Set (E n)}
  {U : X → Solution n R α} {O : X → End n} {u : E n → ℝ}

variable {k : ℕ} {a : ℝ} {g : E n → ℝ} {v : Solution n R α}

variable {b : E n}

theorem gradients_succ (hR : 0 < R) (hk : 1 ≤ k) (hkn : k < n)
    (hs : s ⊆ disk n R) (h : Level k a g v) (hg : ContDiffOn ℝ ∞ g (disk n R))
    (ho : SmoothRotations R α (lift v)) (hb : ‖b‖ = 1) (hne : ∀ x ∈ s, ⟪b,x⟫ ≠ 0)
    (hi : Gradients s m R α (lift v)) : Gradients s (m+1) R α (lift v) := by
  intro X _ _ O U hf
  have hr := mixed_residual hR hs ho hf hi hb hne
  have hh := mixed_unknown hR hk hkn hs h hg hf hi hne hr
  have hc : AllMixed s m (fun t x => Hess (lift (U t)) x) :=
    (hr.add (hh.smul (mixed_outer _ _))).ext fun _ _ _ => (residual_add _ _ _).symm
  exact mixed_second hR hs hf.regular (mixed_hessian hR hs hc)

theorem Level.patch (h : Level k a g v) (hR : 0 < R) (hk : 1 ≤ k) (hkn : k < n)
    (hg : ContDiffOn ℝ ∞ g (disk n R)) (ho : SmoothRotations R α (lift v))
    (hs : s ⊆ disk n R) (hb : ‖b‖ = 1) (hne : ∀ x ∈ s, ⟪b,x⟫ ≠ 0) :
    ContDiffOn ℝ ∞ (lift v) s := by
  have hi (m : ℕ) : Gradients s (m+1) R α (lift v) := by
    induction m with
    | zero => exact gradients_one hR hs _ _
    | succ m ih => exact gradients_succ hR hk hkn hs h hg ho hb hne ih
  have hf : OrbitFamily (lift v) (fun _ : ℝ => eye n) (fun _ => v) :=
    ⟨⟨contDiffAt_const,rfl,Eventually.of_forall fun _ => ortho_eye _⟩,
      contDiffAt_const,Eventually.of_forall fun _ => fun _ _ => rfl⟩
  apply contDiffOn_infty.mpr
  intro m
  have hc := (mixed_value hR hs hf.regular (hi m hf)).spatial
  exact hc.of_le (by exact_mod_cast (show m ≤ m+1+1 by omega))

theorem Level.noncentral (h : Level k a g v) (hR : 0 < R) (hk : 1 ≤ k) (hkn : k < n)
    (hg : ContDiffOn ℝ ∞ g (disk n R)) (hα : 0 < α) (ha : α ≤ 1)
    (hx : x ∈ disk n R) (hn : x ≠ 0) :
    ContDiffWithinAt ℝ ∞ (lift v) (disk n R) x := by
  obtain ⟨β,hβ,hb⟩ := exists_between hα
  have ho : SmoothRotations R β (lift v) := h.rotations hR hβ hb ha hk hkn hg
  let b := ‖x‖⁻¹ • x
  have hbn : ‖b‖ = 1 := by simp [b,hn]
  have hi : ⟪b,x⟫ ≠ 0 := by simp [b,real_inner_smul_left,hn]
  let S := disk n R ∩ {y | ⟪b,y⟫ ≠ 0}
  have hs : S ∈ 𝓝[disk n R] x :=
    inter_mem self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds
      ((innerSL ℝ b).continuous.continuousAt.eventually_ne hi))
  have hh := (h.lower hb.le).patch hR hk hkn hg (by rw [lift_inclusion]; exact ho) (s:=S)
    inter_subset_left hbn (fun _ hy => hy.2)
  rw [lift_inclusion] at hh
  exact (hh x ⟨hx,hi⟩).mono_of_mem_nhdsWithin hs

end CapillaryLp.DiskSpace

