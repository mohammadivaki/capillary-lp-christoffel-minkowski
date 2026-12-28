import CapillaryLp.Kelvin
import TauCeti.Analysis.Holder.MeanValue

/-! # Even data and solutions determined by functions on the closed ball -/
noncomputable section

open Set Metric Filter Topology TauCeti
open scoped NNReal RealInnerProductSpace ContDiff

namespace CapillaryLp.DiskSpace

variable {n : ℕ} {R : ℝ} {α β : ℝ≥0} {x y : E n}

variable {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] {C : ℝ≥0}
  {f : E n → Y} {u : E n → ℝ}

def pack (α : ℝ≥0) (hf : ContinuousOn f (disk n R)) (h : HolderOnWith C α f (disk n R)) :
    H n R α Y :=
  HolderSpace.ofBoundedContinuousFunction
    (BoundedContinuousFunction.mkOfCompact ⟨_,continuousOn_iff_continuous_domRestrict.mp hf⟩)
    h.holderWith.memHolder

@[simp] theorem pack_apply (hf : ContinuousOn f (disk n R)) (h : HolderOnWith C α f (disk n R))
    (p : disk n R) : pack α hf h p = f p := rfl

theorem raw_pack (hf : ContinuousOn f (disk n R)) (h : HolderOnWith C α f (disk n R)) :
    EqOn (raw (pack α hf h)) f (disk n R) :=
  fun _ hx => raw_apply _ hx

theorem pack_bound (hf : ContinuousOn f (disk n R)) (h : HolderOnWith C α f (disk n R))
    {M : ℝ} (hM : 0 ≤ M) (hb : ∀ x ∈ disk n R, ‖f x‖ ≤ M) :
    ‖pack α hf h‖ ≤ M + C :=
  HolderSpace.norm_le_of_norm_le_of_holderWith hM (fun p => hb _ p.2) h.holderWith

def datum (α : ℝ≥0) (hu : ContinuousOn u (disk n R)) (h : HolderOnWith C α u (disk n R))
    (he : EvenOn R u) : Target n R α :=
  ⟨pack α hu h,fun x hx => by
    rw [raw_pack hu h (show -x ∈ disk n R by simpa using hx),raw_pack hu h hx,he _ hx]⟩

theorem pack_c1 (hα : α ≤ 1) (hf : ContDiffOn ℝ 1 f (disk n R)) :
    ∃ g : H n R α Y, ∀ p : disk n R, g p = f p := by
  obtain ⟨_,h⟩ := hf.exists_holderOnWith (disk_convex n R) (disk_compact n R) hα
  exact ⟨pack α hf.continuousOn h,fun _ => rfl⟩

theorem isJet_of_fields {v : H n R α (Fields n)}
    (hu : C2 R u) (hr : Robin R u) (he : EvenOn R u)
    (hv : ∀ p : disk n R, v p = (u p,fderiv ℝ u p,D2 u p)) : IsJet v := by
  have h₀ : EqOn (raw (valL v)) u (disk n R) :=
    fun x hx => by rw [raw_apply _ hx,valL_apply,hv]
  have h₁ : EqOn (raw (gradL v)) (fderiv ℝ u) (disk n R) :=
    fun x hx => by rw [raw_apply _ hx,gradL_apply,hv]
  have h₂ : EqOn (raw (hessL v)) (D2 u) (disk n R) :=
    fun x hx => by rw [raw_apply _ hx,hessL_apply,hv]
  constructor
  · intro x hx
    rw [h₁ hx]
    exact (hu.diff hx).hasFDerivAt.hasFDerivWithinAt.congr h₀ (h₀ hx)
  · intro x hx
    rw [h₂ hx]
    exact (hu.diffD hx).hasFDerivAt.hasFDerivWithinAt.congr h₁ (h₁ hx)
  · intro x hx
    rw [h₀ (show -x ∈ disk n R by simpa using hx),h₀ hx,he x hx]
  · intro x hx
    rw [h₀ (mem_disk.mpr hx.le),h₁ (mem_disk.mpr hx.le),hr x hx]

theorem bundle (hα : α ≤ 1) (hu : C2 R u) (hr : Robin R u) (he : EvenOn R u)
    (hb : HolderOnWith C α (D2 u) (disk n R)) :
    ∃ v : Solution n R α, EqOn (lift v) u (disk n R) := by
  obtain ⟨f,hf⟩ := pack_c1 hα (f:=u) (R:=R) fun x hx =>
    ((hu x hx).of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2)).contDiffWithinAt
  obtain ⟨g,hg⟩ := pack_c1 hα (f:=fderiv ℝ u) (R:=R) fun x hx =>
    ((hu x hx).fderiv_right (m:=1) (by norm_num)).contDiffWithinAt
  let b := pack α (of_c2 hu hr).cont hb
  let w := HolderSpace.prodMkL (f,HolderSpace.prodMkL (g,b))
  have hw : w ∈ space n R α := isJet_of_fields hu hr he fun p => by simp [w,hf,hg,b]
  refine ⟨⟨w,hw⟩,fun x hx => ?_⟩
  rw [lift_in _ hx,raw_apply _ hx]
  simp [w,hf]

theorem bundle_c3 (hα : α ≤ 1) (hu : ∀ x ∈ disk n R, ContDiffAt ℝ 3 u x)
    (hr : Robin R u) (he : EvenOn R u) :
    ∃ v : Solution n R α, EqOn (lift v) u (disk n R) := by
  have hb : ContDiffOn ℝ 1 (D2 u) (disk n R) :=
    fun _ hx => (cd3_D2 (hu _ hx)).contDiffWithinAt
  obtain ⟨_,h⟩ := hb.exists_holderOnWith (disk_convex n R) (disk_compact n R) hα
  exact bundle hα (fun _ hx => cd3_to2 (hu _ hx)) hr he h

end CapillaryLp.DiskSpace

