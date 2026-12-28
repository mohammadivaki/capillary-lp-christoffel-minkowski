import CapillaryLp.MotionBounds
import CapillaryLp.Moves
import CapillaryLp.SecondIso

/-! # The difference quotient and its gradient -/
noncomputable section

open Set Metric Filter Topology TauCeti
open scoped NNReal RealInnerProductSpace ContDiff

namespace CapillaryLp.DiskSpace

variable {ι : Type} {n : ℕ} {R : ℝ} {α : ℝ≥0} {x y : E n}
    {X Y Z : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {f f' : E n → X} {g : E n → Y} {D : E n → E n →L[ℝ] X} {m j : ℕ}
    {u v : E n → ℝ} {a b : E n}

variable {F H : ι → E n → X} {G : ι → E n → Y}
    {r t : ℝ} {T : ι → ℝ} {Φ : ℝ → E n → E n}

variable {V : E n → E n}

variable {U : ι → E n → ℝ} {A : E n → DualMat n}
open Matrix
open scoped Matrix.Norms.Elementwise


def sec (Φ : ℝ → E n → E n) (u : E n → ℝ) (t : ℝ) :=
  t⁻¹ • (u ∘ Φ t - u)

namespace Moves

variable (h : Moves R r Φ V)
include h

theorem compose (hu : C2 R u) (ht : t ∈ Icc 0 r) : C2 R (u ∘ Φ t) :=
  fun x hx => (hu _ (h.maps t ht hx)).comp x ((h.smooth ht _ hx).of_le (by simp))

theorem sec_c2 (hu : C2 R u) (ht : t ∈ Icc 0 r) : C2 R (sec Φ u t) :=
  fun _ hx => contDiffAt_const.smul ((h.compose hu ht _ hx).sub (hu _ hx))

theorem sec_D (hu : C2 R u) (ht : t ∈ Icc 0 r) (hx : x ∈ disk n R) :
    fderiv ℝ (sec Φ u t) x = t⁻¹ •
      ((fderiv ℝ u (Φ t x)).comp (fderiv ℝ (Φ t) x) - fderiv ℝ u x) := by
  have hc := (h.compose hu ht).diff hx
  rw [sec,fderiv_const_smul (hc.sub (hu.diff hx)),fderiv_sub hc (hu.diff hx),
    fderiv_comp _ (hu.diff (h.maps _ ht hx)) ((h.smooth ht _ hx).differentiableAt (by simp))]

theorem sec_robin (hu : C2 R u) (hb : Robin R u) (ht : t ∈ Icc 0 r) : Robin R (sec Φ u t) := by
  intro x hx
  rw [h.sec_D hu ht (mem_disk.mpr hx.le)]
  simp [sec,h.radial _ ht x hx,hb x hx,hb _ (h.sphere t ht x hx)]

theorem sec_uniform (hr : RangeCondition R α) (ht : ∀ i, T i ∈ Ioc 0 r)
    (hu : C2 R u) (hf : Regular R α 2 u) :
    Uniform α (fun i => sec Φ u (T i)) (disk n R) := by
  have hm := h.delta hr ht (fun _ hx => hu.diff hx) (hf.grad hr.pos hu).holds
  exact hm.congr fun i x _ => by simp [quotient,sec,h.zero,smul_eq_mul]

theorem sec_gradient (hr : RangeCondition R α) (ht : ∀ i, T i ∈ Ioc 0 r)
    (hu : C2 R u) (hf : Regular R α 2 u) :
    Uniform α (fun i => fderiv ℝ (sec Φ u (T i))) (disk n R) := by
  have hi (i) := Ioc_subset_Icc_self (ht i)
  have hg := uniform_slice hr.low hi (h.pre (hf.grad hr.pos hu).holds)
  have hd := h.isJoint.spatial.delta hr ht
  have hw := h.delta hr ht (fun _ hx => hu.diffD hx) (hf.hess hr.pos hu).holds
  apply Uniform.clm
  intro a
  refine ((hg.ap (hd.eval a)).plus (hw.eval a)).congr ?_
  intro i x hx
  dsimp only
  rw [h.sec_D hu (hi i) hx]
  simp [quotient,h.zero,map_sub]
  ring

end Moves


end CapillaryLp.DiskSpace

