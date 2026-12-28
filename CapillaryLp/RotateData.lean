import CapillaryLp.Extension
import CapillaryLp.LocalInverse
import CapillaryLp.Rotation

/-! # Smooth dependence of the data on a linear change of coordinates -/
noncomputable section

open Set Metric Filter Topology TauCeti
open scoped NNReal RealInnerProductSpace ContDiff

namespace CapillaryLp.DiskSpace

variable {n : ℕ} {R : ℝ} {α β : ℝ≥0} {x y : E n}

variable {T S : E n →L[ℝ] E n} {u : E n → ℝ}

def applyTo (b : H n R α (E n)) : (E n →L[ℝ] E n) →L[ℝ] H n R α (E n) :=
  LinearMap.toContinuousLinearMap {
    toFun := fun T => HolderSpace.compLeftL T b
    map_add' := by intros; exact HolderSpace.ext fun _ => rfl
    map_smul' := by intros; exact HolderSpace.ext fun _ => rfl }

@[simp] theorem applyTo_eq (b : H n R α (E n)) (T : E n →L[ℝ] E n) (p : disk n R) :
    applyTo b T p = T (b p) := rfl

theorem data_orbit (hR : 0 < R) (ha : α ≤ 1) (hu : ContDiffOn ℝ ∞ u (disk n R))
    (he : EvenOn R u) :
    ∃ F : (E n →L[ℝ] E n) → Target n R α, ContDiff ℝ ∞ F ∧
      ∀ T, Ortho T → ∀ p : disk n R, (F T).val p = u (T p) := by
  obtain ⟨g,hg,hgu⟩ := extend_disk hR hu
  obtain ⟨b,hb⟩ := pack_c1 (R:=R) (n:=n) ha (f:=id) contDiffOn_id
  have hc : ContDiff ℝ ∞ (post (α:=α) (X:=disk n R) g) :=
    contDiff_iff_contDiffAt.mpr fun _ => (post_smooth (G:=g) fun _ =>
      Eventually.of_forall fun _ => hg.contDiffAt).1
  refine ⟨fun T => project (post g (applyTo b T)),
    project.contDiff.comp (hc.comp (applyTo b).contDiff),?_⟩
  intro T h p
  apply project_eq _ (h.even he)
  intro q
  rw [(post_smooth (G:=g) (f:=applyTo b T) (fun _ =>
    Eventually.of_forall fun _ => hg.contDiffAt)).2.self_of_nhds q,
    applyTo_eq,hb,id_eq,hgu (h.mem q.2)]
  rfl

end CapillaryLp.DiskSpace

