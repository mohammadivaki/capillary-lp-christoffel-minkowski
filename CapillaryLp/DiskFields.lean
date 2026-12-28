import CapillaryLp.Higher
import TauCeti.Analysis.Holder.Normed
import TauCeti.Analysis.Calculus.UniformLimitsDeriv

/-! # Hölder fields on the closed ball -/
noncomputable section

open Set Metric Filter Topology TauCeti
open scoped NNReal RealInnerProductSpace ContDiff

namespace CapillaryLp.DiskSpace

variable {n : ℕ} {R : ℝ} {α β : ℝ≥0} {x y : E n}

abbrev Form (n : ℕ) := E n →L[ℝ] ℝ
abbrev Fields (n : ℕ) := ℝ × Form n × Bil n
abbrev H (n : ℕ) (R : ℝ) (α : ℝ≥0) (Y : Type*) [NormedAddCommGroup Y] [NormedSpace ℝ Y] :=
  HolderSpace α (disk n R) Y

variable {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]

def raw (f : H n R α Y) (x : E n) : Y := by
  classical
  exact if hx : x ∈ disk n R then f ⟨x,hx⟩ else 0

theorem raw_apply (f : H n R α Y) (hx : x ∈ disk n R) : raw f x = f ⟨x,hx⟩ := by
  simp [raw,hx]

@[simp] theorem raw_coe (f : H n R α Y) (p : disk n R) : raw f p = f p := raw_apply f p.2

@[simp] theorem raw_zero : raw (0 : H n R α Y) = 0 := by
  funext x
  simp [raw]

theorem raw_add (f g : H n R α Y) : raw (f + g) = raw f + raw g := by
  funext x
  by_cases hx : x ∈ disk n R <;> simp [raw,hx]

theorem raw_smul (t : ℝ) (f : H n R α Y) : raw (t • f) = t • raw f := by
  funext x
  by_cases hx : x ∈ disk n R <;> simp [raw,hx]

theorem raw_cont (f : H n R α Y) : ContinuousOn (raw f) (disk n R) := by
  rw [continuousOn_iff_continuous_domRestrict]
  exact f.continuous.congr fun p => (raw_coe f p).symm

theorem raw_holder (f : H n R α Y) : HolderOnWith ‖f‖₊ α (raw f) (disk n R) :=
  f.holderOnWith_of_apply_eq fun p => (raw_coe f p).symm

theorem raw_bound (f : H n R α Y) (hx : x ∈ disk n R) : ‖raw f x‖ ≤ ‖f‖ := by
  rw [raw_apply _ hx]
  exact f.norm_apply_le _

theorem raw_limit {ι : Type*} {l : Filter ι} {u : ι → H n R α Y} {v : H n R α Y}
    (h : Tendsto u l (𝓝 v)) :
    TendstoUniformlyOn (fun i => raw (u i)) (raw v) l (disk n R) := by
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  have he : Tendsto (fun i => ‖v - u i‖) l (𝓝 0) := by
    simpa using ((tendsto_const_nhds (x := v)).sub h).norm
  filter_upwards [he.eventually (gt_mem_nhds hε)] with i hi
  intro x hx
  rw [dist_eq_norm,raw_apply v hx,raw_apply _ hx]
  exact lt_of_le_of_lt ((v-u i).norm_apply_le _) hi

def valL : H n R α (Fields n) →L[ℝ] H n R α ℝ :=
  HolderSpace.compLeftL (ContinuousLinearMap.fst ℝ _ _)

def gradL : H n R α (Fields n) →L[ℝ] H n R α (Form n) :=
  HolderSpace.compLeftL ((ContinuousLinearMap.fst ℝ _ _) ∘L (ContinuousLinearMap.snd ℝ _ _))

def hessL : H n R α (Fields n) →L[ℝ] H n R α (Bil n) :=
  HolderSpace.compLeftL ((ContinuousLinearMap.snd ℝ _ _) ∘L (ContinuousLinearMap.snd ℝ _ _))

@[simp] theorem valL_apply (u : H n R α (Fields n)) (p : disk n R) :
    valL u p = (u p).1 := by simp [valL]
@[simp] theorem gradL_apply (u : H n R α (Fields n)) (p : disk n R) :
    gradL u p = (u p).2.1 := by simp [gradL]
@[simp] theorem hessL_apply (u : H n R α (Fields n)) (p : disk n R) :
    hessL u p = (u p).2.2 := by simp [hessL]

end CapillaryLp.DiskSpace

