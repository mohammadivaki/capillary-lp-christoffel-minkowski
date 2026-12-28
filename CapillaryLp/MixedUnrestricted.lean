import CapillaryLp.MixedIdentity

/-! # The mixed-volume identity without a sign condition on the support -/
noncomputable section

open Set Metric Filter Topology
open scoped RealInnerProductSpace ContDiff

namespace CapillaryLp

variable {n : ℕ} {R : ℝ} {u v : E n → ℝ} {x y : E n}

open MeasureTheory ConvexBody Matrix Function

variable {g f s : E n → ℝ} {k : ℕ} {a b : ℝ} {U : Fin n → E n → ℝ}

theorem firstMV_add (A B : Solid (n+1)) (X : Fin n → Solid (n+1)) :
    firstMV (A+B) X = firstMV A X + firstMV B X := by
  simpa only [firstMV,Fin.update_cons_zero] using mixedVolume_update_add (Fin.cons A X) 0 A B

theorem mixedIntegral_add (hf : C2 R f) (hg : C2 R g) (X : Fin n → Caps n R) :
    mixedIntegral (f+g) X = mixedIntegral f X + mixedIntegral g X := by
  have hi {u : E n → ℝ} (hu : C2 R u) :
      IntegrableOn (fun x => u x * mixedDensity X x) (disk n R) volume :=
    (hu.cont.mul (mixedDensity_cont X)).integrableOn_compact (disk_compact n R)
  simp only [mixedIntegral,Pi.add_apply,add_mul]
  exact integral_add (hi hf) (hi hg)

theorem positive_sum (hR : 0 < R) (hf : C2 R f) :
    ∃ g, Cap R g ∧ Positive R g ∧ Positive R (f+g) := by
  have hc : ContinuousOn (fun x => f x / model R x) (disk n R) :=
    hf.cont.div (model_smooth R).continuous.continuousOn (fun x _ => (model_pos hR x).ne')
  obtain ⟨x,_,hx⟩ := (disk_compact n R).exists_isMinOn ⟨_,zero_mem_disk n hR.le⟩ hc
  let t := 1 + |f x / model R x|
  have ht : 0 < t := by unfold t; positivity
  refine ⟨t • model R,(model_cap n R).smul ht,fun y _ => mul_pos ht (model_pos hR y),?_⟩
  intro y hy
  have hh : -t < f y / model R y := lt_of_lt_of_le (by
    change -t < f x / model R x
    unfold t
    linarith [neg_abs_le (f x / model R x)]) (hx hy)
  have he := (lt_div_iff₀ (model_pos hR y)).mp hh
  change 0 < f y + t * model R y
  linarith

theorem mixed_integral_general (hn : 0 < n) (hR : 0 < R) (hf : Cap R f)
    (X : Fin n → Caps n R) : mixedIntegral f X = mixedSolid f X := by
  obtain ⟨g,hg,hp,hs⟩ := positive_sum hR hf.reg
  have h := mixed_integral hn hR (hf.add hg) hs X
  rw [mixedIntegral_add hf.reg hg.reg,mixed_integral hn hR hg hp] at h
  unfold mixedSolid at h ⊢
  rwa [solid_add hn hR hf hg,firstMV_add,mul_add,add_left_inj] at h


end CapillaryLp

