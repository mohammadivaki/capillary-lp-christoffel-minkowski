import CapillaryLp.MixedProportional
import CapillaryLp.MixedUnrestricted

/-! # Horizontal translations and mixed integrals -/
noncomputable section

open Set Metric Filter Topology
open scoped RealInnerProductSpace ContDiff

namespace CapillaryLp

variable {n : ℕ} {R : ℝ} {u v : E n → ℝ} {x y : E n}

open MeasureTheory ConvexBody Matrix

variable {g f l m U W : E n → ℝ} {a b c t : ℝ} {k : ℕ}

variable {X : Fin n → Caps (n+1) R} {A B V : Caps (n+1) R}

theorem linear_hess (L : E n →L[ℝ] ℝ) (x : E n) : Hess L x = 0 := by
  ext i j
  have he : fderiv ℝ (⇑L) = fun _ => L := funext fun _ => L.hasFDerivAt.fderiv
  rw [Hess_apply,D2,he,fderiv_fun_const]
  rfl

theorem Cap.sub_linear (hu : Cap R u) (L : E n →L[ℝ] ℝ) : Cap R (u-⇑L) := by
  have hd : C2 R (u-⇑L) := fun _ hx => (hu.reg _ hx).sub L.contDiff.contDiffAt
  refine ⟨hd,fun x hx d hd' => ?_,fun x hx => ?_⟩
  · rw [← form_Hess (hd _ hx),Hess_sub (hu.reg _ hx) L.contDiff.contDiffAt,linear_hess,sub_zero,
      form_Hess (hu.reg _ hx)]
    exact hu.pos _ hx d hd'
  rw [fderiv_sub (hu.reg.diff (mem_disk.mpr hx.le)) L.differentiableAt,L.hasFDerivAt.fderiv]
  change fderiv ℝ u x x - L x = u x - L x
  rw [hu.robin _ hx]

def centered (A : Caps n R) : Caps n R :=
  ⟨A.val-⇑(fderiv ℝ A.val 0),A.property.sub_linear _⟩

theorem centered_hess (A : Caps n R) (hx : x ∈ disk n R) :
    Hess (centered A).val x = Hess A.val x := by
  let L := fderiv ℝ A.val 0
  change Hess (A.val-⇑L) x = _
  rw [Hess_sub (A.property.reg _ hx) L.contDiff.contDiffAt,linear_hess,sub_zero]

theorem centered_pos (hn : 0 < n) (hR : 0 < R) (A : Caps n R) :
    Positive R (centered A).val := by
  intro x hx
  have hp := A.property.height_pos (x:=0) hn (by simpa)
  have he := A.property.le (zero_mem_disk n hR.le) hx
  rw [plane_point,sub_zero] at he
  rw [height_zero] at hp
  change 0 < A.val x - fderiv ℝ A.val 0 x
  linarith

theorem mixedPair_cons (hR : 0 < R) (X : Fin n → Caps (n+1) R) (A B : Caps (n+1) R) :
    mixedPair X A B = ((↑(n+1):ℝ)+1) * mixedVolume (Fin.cons (solid R A.val)
      (Fin.cons (solid R B.val) (fun i => solid R (X i).val))) := by
  rw [mixedPair,mixed_integral_general (by omega) hR A.property,mixedSolid,firstMV,
    cons_map (fun v : Caps (n+1) R => solid R v.val)]

theorem mixedPair_comm (hR : 0 < R) (X : Fin n → Caps (n+1) R) (A B : Caps (n+1) R) :
    mixedPair X A B = mixedPair X B A := by
  rw [mixedPair_cons hR,mixedPair_cons hR X B A,cons_swap mixedVolume_comp_perm]

theorem mixedPair_congr (X : Fin n → Caps (n+1) R) (A : Caps (n+1) R)
    (he : EqOn (Hess B.val) (Hess V.val) (disk (n+1) R)) :
    mixedPair X A B = mixedPair X A V := by
  refine setIntegral_congr_fun (disk_compact _ _).measurableSet fun x hx => ?_
  rw [← mixedFirst_apply,← mixedFirst_apply,he hx]

theorem mixedPair_centered (hR : 0 < R) (X : Fin n → Caps (n+1) R) (A B : Caps (n+1) R) :
    mixedPair X (centered A) (centered B) = mixedPair X A B := by
  rw [mixedPair_congr _ _ (fun _ hx => centered_hess B hx),mixedPair_comm hR X _ B,
    mixedPair_congr _ _ (fun _ hx => centered_hess A hx),mixedPair_comm hR]

end CapillaryLp

