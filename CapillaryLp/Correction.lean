import CapillaryLp.ReflectedHolder
import CapillaryLp.Frame

/-! # The scalar correction to the reflected Hessian -/
noncomputable section

open Set Metric Filter Topology TauCeti.PDE TauCeti.PDE.Capillary
open scoped NNReal RealInnerProductSpace ContDiff

namespace CapillaryLp.EK

variable {n N : ℕ} {R r S ρ h l L B M K J δ γ θ : ℝ} {α : ℝ≥0} {x y z a b : E n}
    {u : E n → ℝ} {A : E n → Mat n} {f g : Fin N → E n → ℝ}

open DiskSpace Matrix
open scoped Matrix.Norms.Elementwise

variable {k : ℕ} {X Y P Q : Mat n} {V W : Set (Mat n)}

def correction (R : ℝ) (u : E n → ℝ) :=
  glue R (fun _ => 0) (fun x => height u (invPt R x) * (2/R^2))

theorem correction_out (hR : 0 < R) (hr : Robin R u) :
    EqOn (correction R u) (fun x => height u (invPt R x) * (2/R^2)) (DiskSpace.outer n R) :=
  glue_out fun x hx => by simp [invPt_rim hR hx,height,hr x hx]

theorem kelvin_formula (hR : 0 < R) (hu : C2 R u) (hr : Robin R u) (x : E n) :
    Hess (kelvin R u) x = shrink R x • reflect R (Hess u) x + correction R u x • 1 := by
  by_cases hx : ‖x‖ ≤ R
  · have hc : C2 R (kelvin R u) := fun _ _ => ((of_c2 hu hr).kelvin_cd hR).contDiffAt
    rw [disk_Hess_eq hR hc hu kelvin_in (mem_disk.mpr hx)]
    simp [shrink,reflect,correction,glue,hx]
  · rw [Hess_kelvin hR hu hr (show x ∈ DiskSpace.outer n R from le_of_not_ge hx)]
    simp [shrink,reflect,correction,glue,hx,smul_smul]

variable {ι : Type*} {U : ι → E n → ℝ} {D : ℝ≥0}

theorem correction_uniform (hR : 0 < R) (hu : ∀ i, C2 R (U i)) (hr : ∀ i, Robin R (U i))
    (h : ∀ i, DiskSpace.JetBound R D (U i)) :
    Uniform 1 (fun i => correction R (U i)) (disk n (2*R)) := by
  have hc := (DiskSpace.uniform_height (α:=1) (by norm_num) le_rfl hu h).pre_inv hR
  obtain ⟨K,M,hb⟩ := hc.post (F:=fun t => t * (2/R^2)) (contDiff_id.mul contDiff_const)
  have he : Holds 1 (fun _ : E n => (0:ℝ)) (disk n R) :=
    holds_c1 le_rfl (disk_compact _ _) (fun _ _ => contDiffAt_const)
  obtain ⟨L,hL⟩ := he
  refine ⟨L+K,M,fun i => ⟨holder_across hR (hL.congr glue_in.symm)
    ((hb i).1.congr ((correction_out hR (hr i)).symm.mono inter_subset_right)),?_⟩⟩
  intro x hx
  rcases le_total ‖x‖ R with hy|hy
  · simp [correction,glue,hy]
  · dsimp only
    rw [correction_out hR (hr i) hy]
    exact (hb i).2 _ ⟨hx,hy⟩

theorem lip_holds {F : Type*} [NormedAddCommGroup F] {f : E n → F} (ha : α ≤ 1)
    (h : LipschitzOnWith D f (disk n R)) : Holds α f (disk n R) := by
  obtain ⟨M,hM⟩ := (disk_compact _ _).exists_bound_of_continuousOn h.continuousOn
  exact ⟨_,h.holderOnWith_of_norm_le (M:=M.toNNReal)
    (fun x hx => (hM x hx).trans (Real.le_coe_toNNReal _)) ha⟩

theorem kelvin_holds (hR : 0 < R) (hu : C3 R u) (hr : Robin R u)
    (hα : 0 < α) (ha : α ≤ 1) (hc : LipschitzOnWith D (correction R u) (disk n (2*R))) :
    Holds α (D2 (kelvin R u)) (disk n (2*R)) := by
  obtain ⟨_,hs⟩ := shrink_lip n hR
  have he := reflect_holds hR hα ha hu.c2 hr
    (holds_c1 ha (disk_compact _ _) fun _ hx => cd3_Hess (hu _ hx))
  have hg := (lip_holds ha hs).prod (he.prod (lip_holds ha hc))
  have hf : Holds α (Hess (kelvin R u)) (disk n (2*R)) := by
    refine (hg.comp (g:=fun p : ℝ × Mat n × ℝ => p.1 • p.2.1 + p.2.2 • (1 : Mat n))
      hα (disk_compact _ _) ?_).congr (fun _ _ => (kelvin_formula hR hu.c2 hr _).symm)
    intro x _
    exact (contDiffAt_fst.smul contDiffAt_snd.fst).add (contDiffAt_snd.snd.smul contDiffAt_const)
  exact (hf.clm (toBil n)).congr fun _ _ =>
    toBil_Hess ((of_c2 hu.c2 hr).kelvin_cd hR).contDiffAt

end CapillaryLp.EK

