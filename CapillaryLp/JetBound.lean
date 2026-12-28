import CapillaryLp.UniformHolder

/-! # The norm of a solution in terms of its derivatives -/
noncomputable section

open Set Metric Filter Topology TauCeti
open scoped NNReal RealInnerProductSpace ContDiff

namespace CapillaryLp.DiskSpace

variable {n : ℕ} {R : ℝ} {α β : ℝ≥0} {x y : E n}

variable {M K : ℝ≥0} {v : Solution n R α} {u : E n → ℝ}

structure JetBound (R : ℝ) (M : ℝ≥0) (u : E n → ℝ) : Prop where
  val : ∀ x ∈ disk n R, ‖u x‖ ≤ M
  first : ∀ x ∈ disk n R, ‖fderiv ℝ u x‖ ≤ M
  second : ∀ x ∈ disk n R, ‖D2 u x‖ ≤ M

theorem JetBound.val_lip (h : JetBound R M u) (hu : C2 R u) :
    LipschitzOnWith M u (disk n R) :=
  (disk_convex _ _).lipschitzOnWith_of_nnNorm_fderiv_le (fun _ hx => hu.diff hx)
    (fun _ hx => NNReal.coe_le_coe.mp (h.first _ hx))

theorem JetBound.first_lip (h : JetBound R M u) (hu : C2 R u) :
    LipschitzOnWith M (fderiv ℝ u) (disk n R) :=
  (disk_convex _ _).lipschitzOnWith_of_nnNorm_fderiv_le (fun _ hx => hu.diffD hx)
    (fun _ hx => NNReal.coe_le_coe.mp (h.second _ hx))

theorem JetBound.val_holder (h : JetBound R M u) (hu : C2 R u) (ha : α ≤ 1) :
    HolderOnWith (M+2*M) α u (disk n R) :=
  (h.val_lip hu).holderOnWith_of_norm_le h.val ha

theorem JetBound.first_holder (h : JetBound R M u) (hu : C2 R u) (ha : α ≤ 1) :
    HolderOnWith (M+2*M) α (fderiv ℝ u) (disk n R) :=
  (h.first_lip hu).holderOnWith_of_norm_le h.first ha

@[simp] theorem lift_inclusion (h : β ≤ α) (v : Solution n R α) :
    lift (inclusion h v) = lift v :=
  congrArg (kelvin R) (raw_congr (u:=value (inclusion h v)) (v:=value v) fun p => by simp)

theorem jet_bound (hR : 0 < R) (h : β ≤ α) (hv : ‖inclusion h v‖ ≤ M) :
    JetBound R M (lift v) := by
  have he (x : E n) (hx : x ∈ disk n R) := ((inclusion h v).val.norm_apply_le ⟨x,hx⟩).trans hv
  have hb (x : E n) (hx : x ∈ disk n R) :
      ‖lift v x‖ ≤ M ∧ ‖fderiv ℝ (lift v) x‖ ≤ M ∧ ‖D2 (lift v) x‖ ≤ M := by
    simpa only [jet_at hR,lift_inclusion,Prod.norm_def,max_le_iff] using he x hx
  exact ⟨fun _ hx => (hb _ hx).1,fun _ hx => (hb _ hx).2.1,fun _ hx => (hb _ hx).2.2⟩

theorem jet_norm (hR : 0 < R) (ha : α ≤ 1)
    (h : JetBound R M (lift v)) (hb : HolderOnWith K α (D2 (lift v)) (disk n R)) :
    ‖v‖ ≤ (M:ℝ) + (max (M+2*M) (max (M+2*M) K) : ℝ≥0) := by
  have hu := lift_c2 hR v
  have hw := (h.val_holder hu ha).prodMk ((h.first_holder hu ha).prodMk hb)
  refine HolderSpace.norm_le_of_norm_le_of_holderWith (f:=v.val) M.coe_nonneg ?_ ?_
  · intro p
    rw [jet_at hR,Prod.norm_def,Prod.norm_def]
    exact max_le (h.val _ p.2) (max_le (h.first _ p.2) (h.second _ p.2))
  · have he : (v.val : disk n R → Fields n) =
        (disk n R).domRestrict (fun x => (lift v x, fderiv ℝ (lift v) x, D2 (lift v) x)) :=
      funext (jet_at hR v)
    rw [he]
    exact hw.holderWith

theorem uniform_height {ι : Type*} {f : ι → E n → ℝ} (hα : 0 < α) (ha : α ≤ 1)
    (hf : ∀ i, C2 R (f i)) (h : ∀ i, JetBound R M (f i)) :
    Uniform α (fun i => height (f i)) (disk n R) := by
  have h₀ : Uniform α f (disk n R) :=
    ⟨_,M,fun i => ⟨(h i).val_holder (hf i) ha,(h i).val⟩⟩
  have h₁ : Uniform α (fun i => fderiv ℝ (f i)) (disk n R) :=
    ⟨_,M,fun i => ⟨(h i).first_holder (hf i) ha,(h i).first⟩⟩
  have hi : Holds α (fun x => x) (disk n R) :=
    holds_c1 ha (disk_compact n R) (fun _ _ => contDiffAt_id)
  exact h₀.sub ((h₁.prod (hi.uniform hα (disk_compact n R))).post
    (F:=fun p : Form n × E n => p.1 p.2) (contDiff_fst.clm_apply contDiff_snd))

end CapillaryLp.DiskSpace

