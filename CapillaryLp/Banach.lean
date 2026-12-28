import CapillaryLp.DiskFields

/-! # The even Robin space and the space of even data -/
noncomputable section

open Set Metric Filter Topology TauCeti
open scoped NNReal RealInnerProductSpace ContDiff

namespace CapillaryLp.DiskSpace

variable {n : ℕ} {R : ℝ} {α β : ℝ≥0} {x y : E n}

def target (n : ℕ) (R : ℝ) (α : ℝ≥0) : Submodule ℝ (H n R α ℝ) where
  carrier := {u | EvenOn R (raw u)}
  zero_mem' := by intro x _; simp
  add_mem' := by
    intro u v hu hv x hx
    rw [raw_add,Pi.add_apply,Pi.add_apply,hu x hx,hv x hx]
  smul_mem' := by
    intro t u hu x hx
    rw [raw_smul,Pi.smul_apply,Pi.smul_apply,hu x hx]

theorem even_limit {a : ℕ → H n R α ℝ} {u : H n R α ℝ}
    (hu : Tendsto a atTop (𝓝 u)) (ha : ∀ i, EvenOn R (raw (a i))) :
    EvenOn R (raw u) := by
  intro x hx
  have hn : -x ∈ disk n R := by simpa using hx
  exact tendsto_nhds_unique ((raw_limit hu).tendsto_at hn)
    (((raw_limit hu).tendsto_at hx).congr fun i => (ha i x hx).symm)

theorem target_closed (n : ℕ) (R : ℝ) (α : ℝ≥0) :
    IsClosed (target n R α : Set (H n R α ℝ)) :=
  IsSeqClosed.isClosed fun _ _ ha hu => even_limit hu ha

abbrev Target (n : ℕ) (R : ℝ) (α : ℝ≥0) := ↥(target n R α)
instance (n : ℕ) (R : ℝ) (α : ℝ≥0) : CompleteSpace (Target n R α) :=
  (target_closed n R α).completeSpace_coe

structure IsJet (u : H n R α (Fields n)) : Prop where
  first : ∀ x ∈ disk n R,
    HasFDerivWithinAt (raw (valL u)) (raw (gradL u) x) (disk n R) x
  second : ∀ x ∈ disk n R,
    HasFDerivWithinAt (raw (gradL u)) (raw (hessL u) x) (disk n R) x
  even : EvenOn R (raw (valL u))
  robin : ∀ x, ‖x‖ = R → raw (gradL u) x x = raw (valL u) x

def space (n : ℕ) (R : ℝ) (α : ℝ≥0) : Submodule ℝ (H n R α (Fields n)) where
  carrier := {u | IsJet u}
  zero_mem' := by
    constructor <;> intro x hx <;> simp only [map_zero,raw_zero,Pi.zero_apply]
    · exact hasFDerivWithinAt_const _ _ _
    · exact hasFDerivWithinAt_const _ _ _
    · rfl
  add_mem' := by
    intro u v (hu : IsJet u) (hv : IsJet v)
    constructor <;> intro x hx <;> simp only [map_add,raw_add,Pi.add_apply]
    · exact (hu.first x hx).add (hv.first x hx)
    · exact (hu.second x hx).add (hv.second x hx)
    · rw [hu.even x hx,hv.even x hx]
    · simp [hu.robin x hx,hv.robin x hx]
  smul_mem' := by
    intro t u (hu : IsJet u)
    constructor <;> intro x hx <;> simp only [map_smul,raw_smul,Pi.smul_apply]
    · exact (hu.first x hx).const_smul t
    · exact (hu.second x hx).const_smul t
    · rw [hu.even x hx]
    · simp [hu.robin x hx]

theorem space_closed (n : ℕ) (R : ℝ) (α : ℝ≥0) :
    IsClosed (space n R α : Set (H n R α (Fields n))) := by
  apply IsSeqClosed.isClosed
  intro a u ha hu
  have h (i) : IsJet (a i) := ha i
  have h₀ := raw_limit ((valL.continuous.tendsto _).comp hu)
  have h₁ := raw_limit ((gradL.continuous.tendsto _).comp hu)
  have h₂ := raw_limit ((hessL.continuous.tendsto _).comp hu)
  refine ⟨fun _ hx => (disk_convex n R).hasFDerivWithinAt_of_tendstoLocallyUniformlyOn
    h₁.tendstoLocallyUniformlyOn (fun i => (h i).first) (fun _ hy => h₀.tendsto_at hy) hx,
    fun _ hx => (disk_convex n R).hasFDerivWithinAt_of_tendstoLocallyUniformlyOn
    h₂.tendstoLocallyUniformlyOn (fun i => (h i).second) (fun _ hy => h₁.tendsto_at hy) hx,
    even_limit ((valL.continuous.tendsto _).comp hu) (fun i => (h i).even),?_⟩
  intro x hx
  have hx' := mem_disk.mpr hx.le
  exact tendsto_nhds_unique (((ContinuousLinearMap.apply ℝ ℝ x).continuous.tendsto _).comp (h₁.tendsto_at hx'))
    ((h₀.tendsto_at hx').congr fun i => ((h i).robin x hx).symm)

abbrev Solution (n : ℕ) (R : ℝ) (α : ℝ≥0) := ↥(space n R α)
instance (n : ℕ) (R : ℝ) (α : ℝ≥0) : CompleteSpace (Solution n R α) :=
  (space_closed n R α).completeSpace_coe

theorem jet (u : Solution n R α) : IsJet u.val := u.property
theorem even (f : Target n R α) : EvenOn R (raw f.val) := f.property

end CapillaryLp.DiskSpace

