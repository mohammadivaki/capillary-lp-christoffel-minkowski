import CapillaryLp.JetBound
import CapillaryLp.ReflectedTrace

/-! # Bounds for the source on the doubled ball -/
noncomputable section

open Set Metric Filter Topology TauCeti
open scoped NNReal RealInnerProductSpace ContDiff

namespace CapillaryLp.DiskSpace

variable {n : ℕ} {R : ℝ} {α β : ℝ≥0} {x y : E n}

open Matrix
open scoped Matrix.Norms.Elementwise

abbrev Lin (n : ℕ) (R : ℝ) (α : ℝ≥0) := Solution n R α →L[ℝ] Target n R α

structure Represents (T : Lin n R α) (A : E n → DualMat n) (c : E n → ℝ) : Prop where
  principal : PrincipalPart R α A
  lower : Holds α c (disk n R)
  equation : ∀ v : Solution n R α, ∀ x ∈ disk n R,
    raw (T v).val x = A x (Hess (lift v) x) - c x * lift v x

variable {A : E n → DualMat n} {c : E n → ℝ} {T : Lin n R α}

abbrev Normalized (T : Lin n R α) :=
  {v : Solution n R α // ‖T v‖ ≤ 1 ∧ ‖inclusion (show 0 ≤ α from bot_le) v‖ ≤ 1}

theorem norm_jet (hR : 0 < R) (v : Normalized T) : JetBound R 1 (lift v.val) :=
  jet_bound hR (show 0 ≤ α from bot_le) (by simpa using v.property.2)

theorem Represents.uniform_trace (h : Represents T A c) (hR : 0 < R) (hα : 0 < α) (ha : α ≤ 1) :
    Uniform α (fun v : Normalized T => fun x => A x (Hess (lift v.val) x)) (disk n R) := by
  have ht : Uniform α (fun v : Normalized T => raw (T v.val).val) (disk n R) := by
    refine ⟨1,1,fun v => ⟨(raw_holder _).mono_const (NNReal.coe_le_coe.mp ?_),fun _ hx =>
      (raw_bound _ hx).trans ?_⟩⟩ <;> simpa using v.property.1
  have hv : Uniform α (fun v : Normalized T => lift v.val) (disk n R) :=
    ⟨_,1,fun v => ⟨(norm_jet hR v).val_holder (lift_c2 hR _) ha,(norm_jet hR v).val⟩⟩
  refine (ht.add ((h.lower.uniform hα (disk_compact n R)).mul hv)).congr ?_
  intro v x hx
  dsimp only
  rw [h.equation v.val _ hx,sub_add_cancel]

theorem Represents.uniform_out (h : Represents T A c) (hR : 0 < R) (hα : 0 < α) (ha : α ≤ 1) :
    Uniform α (fun v : Normalized T => fun x => extendA R A x (Hess (lift v.val) x))
      (annulus n R) := by
  have hu := (h.uniform_trace hR hα ha).pre_inv hR
  have hh := (uniform_height hα ha (fun v : Normalized T => lift_c2 hR v.val)
    (norm_jet hR)).pre_inv hR
  have hq : Holds α (fun x => (q R x)⁻¹) (annulus n R) :=
    holds_c1 ha (annulus_compact n R) (fun _ hx =>
      (q_cd _ _).contDiffAt.inv (q_pos hR (outer_ne hR hx.2)).ne')
  have hc : Holds α (fun x => A x ((2/R^2) • (1 : Mat n))) (disk n R) :=
    h.principal.holder.comp (g:=fun L : DualMat n => L ((2/R^2) • (1 : Mat n)))
      hα (disk_compact n R) (fun _ _ => contDiffAt_id.clm_apply contDiffAt_const)
  have he := ((hq.uniform hα (annulus_compact n R)).mul hu).add
    (((hc.uniform hα (disk_compact n R)).pre_inv hR).mul hh)
  exact he.congr fun v _ hx => (h.principal.trace_jet hR v.val hx.2).symm

theorem Represents.source (h : Represents T A c) (hR : 0 < R) (hα : 0 < α) (ha : α ≤ 1) :
    ∃ K, ∀ v : Normalized T,
      HolderOnWith K α (fun x => extendA R A x (Hess (lift v.val) x)) (disk n (2 * R)) := by
  obtain ⟨K,hK⟩ := (h.uniform_trace hR hα ha).holder
  obtain ⟨L,hL⟩ := (h.uniform_out hR hα ha).holder
  exact ⟨K+L,fun v => holder_across hR ((hK v).congr
    (fun x hx => by dsimp; rw [extendA_in hx])) (hL v)⟩

end CapillaryLp.DiskSpace

