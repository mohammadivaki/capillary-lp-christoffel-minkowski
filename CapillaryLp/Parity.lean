import CapillaryLp.Superposition
import CapillaryLp.Composition

/-! # The even projection and the Hessian under central reflection -/
noncomputable section

open Set Metric Filter Topology TauCeti
open scoped NNReal RealInnerProductSpace ContDiff

namespace CapillaryLp.DiskSpace

variable {n : ℕ} {R : ℝ} {α β : ℝ≥0} {x y : E n}

def antipode (p : disk n R) : disk n R := ⟨-p.val,by rw [mem_disk,norm_neg]; exact mem_disk.mp p.2⟩

@[simp] theorem antipode_twice (p : disk n R) : antipode (antipode p) = p := by
  ext1
  simp [antipode]

theorem antipode_lip (n : ℕ) (R : ℝ) :
    LipschitzWith 1 (antipode : disk n R → disk n R) := by
  apply LipschitzWith.of_dist_le_mul
  intro p q
  simp [antipode,Subtype.dist_eq]

def averageL : H n R α ℝ →L[ℝ] H n R α ℝ :=
  (1/2:ℝ) • (ContinuousLinearMap.id ℝ _ + HolderSpace.compLipschitzL antipode (antipode_lip n R))

theorem averageL_apply (f : H n R α ℝ) (p : disk n R) :
    averageL f p = (1/2:ℝ) * (f p + f (antipode p)) := rfl

theorem average_even (f : H n R α ℝ) : averageL f ∈ target n R α := by
  intro x hx
  let p : disk n R := ⟨x,hx⟩
  change raw (averageL f) (antipode p) = raw (averageL f) p
  rw [raw_coe,raw_coe,averageL_apply,averageL_apply,antipode_twice,add_comm]

def project : H n R α ℝ →L[ℝ] Target n R α :=
  averageL.codRestrict (target n R α) average_even

theorem project_apply (f : H n R α ℝ) (p : disk n R) :
    (project f).val p = (1/2:ℝ) * (f p + f (antipode p)) := rfl

theorem project_eq {f : H n R α ℝ} {g : E n → ℝ} (hf : ∀ p : disk n R, f p = g p)
    (hg : EvenOn R g) (p : disk n R) : (project f).val p = g p := by
  rw [project_apply,hf,hf,show (antipode p).val = -p.val from rfl,hg _ p.2]
  ring

theorem project_id (f : Target n R α) : project f.val = f := by
  refine Subtype.ext (HolderSpace.ext fun p => ?_)
  rw [project_eq (g:=raw f.val) (fun p => (raw_coe _ p).symm) (even f),raw_coe]

theorem hess_even {u : E n → ℝ} (hR : 0 < R) (hu : C2 R u) (he : EvenOn R u)
    (hx : x ∈ disk n R) : Hess u (-x) = Hess u x := by
  let L : E n →L[ℝ] E n := -(ContinuousLinearMap.id ℝ _)
  have hl (z : E n) : L z = -z := rfl
  have hm (z : E n) (hz : z ∈ disk n R) : L z ∈ disk n R := by simpa [hl] using hz
  have hc : C2 R (u ∘ L) :=
    fun z hz => (hu _ (hm z hz)).comp z L.contDiff.contDiffAt
  have heq : EqOn (u ∘ L) u (disk n R) := he
  rw [← disk_Hess_eq hR hc hu heq hx]
  ext i j
  rw [Hess_apply,Hess_apply,D2_comp (hu _ (hm x hx)) L.contDiff.contDiffAt]
  have hd : fderiv ℝ (⇑L) = fun _ => L := funext fun _ => L.hasFDerivAt.fderiv
  simp [D2V,hd,hl]

end CapillaryLp.DiskSpace

