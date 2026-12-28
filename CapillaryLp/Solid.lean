import CapillaryLp.Addition
import CapillaryLp.CoordinateFrame
import Mathlib.Analysis.Convex.Body
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-! # The convex body in the Euclidean space of dimension n + 1 -/
noncomputable section

open Set Metric Filter Topology
open scoped RealInnerProductSpace ContDiff

namespace CapillaryLp

variable {n : ℕ} {R : ℝ} {u v : E n → ℝ} {x y : E n}

open MeasureTheory
open scoped Pointwise

abbrev Solid (n : ℕ) := ConvexBody (E n)

theorem rank_space (n : ℕ) : Module.finrank ℝ (WithLp 2 (Space n)) = n+1 := by
  rw [(WithLp.prodContinuousLinearEquiv 2 ℝ (E n) ℝ).toLinearEquiv.finrank_eq,
    Module.finrank_prod,finrank_euclideanSpace_fin,Module.finrank_self]

theorem ambient_preserves (n : ℕ) : MeasurePreserving (ambient n) volume volume :=
  (straight n).measurePreserving.comp (WithLp.volume_preserving_toLp (E n) ℝ)

def solid (R : ℝ) (u : E n → ℝ) : Solid (n+1) := by
  classical
  exact if h : 0 < n ∧ 0 < R ∧ Cap R u then
    ⟨ambient n '' body R u, (body_convex R u).linear_image (ambient n).toLinearEquiv.toLinearMap,
      (h.2.2.compact h.2.1).image (ambient n).continuous,
      ⟨_,mem_image_of_mem _ (h.2.2.point_mem h.1 (zero_mem_disk n h.2.1.le))⟩⟩
    else 0

theorem coe_solid (hn : 0 < n) (hR : 0 < R) (hu : Cap R u) :
    (solid R u : Set (E (n+1))) = ambient n '' body R u := by
  rw [solid,dite_eq_left ⟨hn,hR,hu⟩]
  rfl

theorem solid_vol (hn : 0 < n) (hR : 0 < R) (hu : Cap R u) :
    volume.real (solid R u : Set (E (n+1))) = volume.real (body R u) := by
  rw [coe_solid hn hR hu]
  have h := (ambient_preserves n).measure_preimage
    ((hu.compact hR).image (ambient n).continuous).measurableSet.nullMeasurableSet
  rw [Set.preimage_image_eq _ (ambient n).injective] at h
  exact congrArg ENNReal.toReal h.symm

theorem solid_add (hn : 0 < n) (hR : 0 < R) (hu : Cap R u) (hv : Cap R v) :
    solid R (u+v) = solid R u + solid R v := by
  apply ConvexBody.ext
  rw [ConvexBody.coe_add,coe_solid hn hR (hu.add hv),coe_solid hn hR hu,
    coe_solid hn hR hv,body_add hn hR hu hv,Set.image_add]

theorem solid_smul (hn : 0 < n) (hR : 0 < R) (hu : Cap R u) {t : ℝ} (ht : 0 < t) :
    solid R (t • u) = t • solid R u := by
  apply ConvexBody.ext
  rw [ConvexBody.coe_smul,coe_solid hn hR (hu.smul ht),coe_solid hn hR hu,body_smul R u ht]
  rw [← Set.image_smul,← Set.image_smul,Set.image_image,Set.image_image]
  simp only [map_smul]

theorem body_interior (hR : 0 < R) (hu : C2 R u) (hp : ∀ x ∈ disk n R, 0 < u x) :
    (interior (body R u)).Nonempty := by
  obtain ⟨x,hx,hm⟩ := (disk_compact n R).exists_isMinOn ⟨_,zero_mem_disk n hR.le⟩ hu.cont
  let S := {z : Space n | 0 < z.2} ∩ {z | ‖z.1‖ * R + z.2 < u x}
  have ho : IsOpen S := (isOpen_lt continuous_const continuous_snd).inter
    (isOpen_lt (by fun_prop) continuous_const)
  have hs : S ⊆ body R u := by
    intro z hz
    refine ⟨hz.1.le,fun y hy => ?_⟩
    exact le_trans (add_le_add_left ((real_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_left (mem_disk.mp hy) (norm_nonneg _))) _)
        (hz.2.le.trans (hm hy))
  refine ⟨(0,u x / 2),interior_maximal hs ho ?_⟩
  have := hp x hx
  simp [S]
  linarith

theorem solid_interior (hn : 0 < n) (hR : 0 < R) (hu : Cap R u)
    (hp : ∀ x ∈ disk n R, 0 < u x) :
    (interior (solid R u : Set (E (n+1)))).Nonempty := by
  rw [coe_solid hn hR hu]
  change (interior ((ambient n).toHomeomorph '' body R u)).Nonempty
  rw [← Homeomorph.image_interior]
  exact (body_interior hR hu.reg hp).image _


end CapillaryLp

