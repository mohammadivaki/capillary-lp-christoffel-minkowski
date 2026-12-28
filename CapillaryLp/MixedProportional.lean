import CapillaryLp.MixedStationary
import CapillaryLp.Touch

/-! # Proportionality of mixed densities and the first matrix argument -/
noncomputable section

open Set Metric Filter Topology
open scoped RealInnerProductSpace ContDiff

namespace CapillaryLp

variable {n : ℕ} {R : ℝ} {u v : E n → ℝ} {x y : E n}

open MeasureTheory ConvexBody Matrix

variable {g f l m U W : E n → ℝ} {a b c t : ℝ} {k : ℕ}

variable {X : Fin n → Caps (n+1) R} {A B V : Caps (n+1) R}

theorem mixed_proportional (hR : 0 < R) (ha : Positive R A.val) (hb : Positive R B.val)
    (he : mixedPair X A A * mixedPair X B B = mixedPair X A B ^ 2) :
    ∃ c : ℝ, 0 < c ∧ EqOn (mixedDensity (Fin.cons B X)) (c • mixedDensity (Fin.cons A X))
      (disk (n+1) R) := by
  have hp := mixedPair_pos hR ha A X
  refine ⟨_,div_pos (mixedPair_pos hR ha B X) hp,
    density_proportional hR (mixedDensity_cont _) (mixedDensity_cont _) ?_⟩
  intro v hv hv'
  let V : Caps (n+1) R := ⟨v,hv⟩
  change mixedPair X V B = _ * mixedPair X V A
  rw [div_mul_eq_mul_div,eq_div_iff hp.ne',mul_comm]
  exact mixed_stationary (V:=V) hR ha hb he hv'

open scoped Matrix.Norms.Elementwise

def mixedFirst (X : Fin n → Caps (n+1) R) (x : E (n+1)) : Mat (n+1) →L[ℝ] ℝ :=
  (disc (n+1)).toContinuousLinearMap (Fin.cons 0 (fun i => Hess (X i).val x)) 0

theorem mixedFirst_apply (X : Fin n → Caps (n+1) R) (x : E (n+1)) (A : Caps (n+1) R) :
    mixedFirst X x (Hess A.val x) = mixedDensity (Fin.cons A X) x := by
  rw [mixedFirst,ContinuousMultilinearMap.toContinuousLinearMap_apply,disc_apply,
    Fin.update_cons_zero,mixedDensity,cons_map (fun v : Caps (n+1) R => Hess v.val x)]

theorem mixedFirst_kernel (hR : 0 < R) (X : Fin (n+1) → Caps (n+2) R)
    (hp : Positive R (X 0).val) {f : E (n+2) → ℝ} (hf : C2 R f) (hr : Robin R f)
    (he : ∀ x ∈ disk (n+2) R, mixedFirst X x (Hess f x) = 0) :
    ∀ x ∈ disk (n+2) R, Hess f x = 0 := by
  let G := X 0
  obtain ⟨t,ht,htc,htp⟩ := G.property.perturb hp hf hr
  let D : Caps (n+2) R := ⟨G.val + t • f,htc⟩
  have h : EqOn (Hess D.val) (Hess G.val) (disk (n+2) R) := by
    refine mixed_equality hR D G htp hp (Fin.tail X) ?_
    rw [show (Fin.cons G (Fin.tail X) : Fin (n+1) → Caps (n+2) R) = X by simp [G]]
    intro x hx
    rw [← mixedFirst_apply,← mixedFirst_apply]
    change mixedFirst X x (Hess (G.val+t • f) x) = _
    rw [Hess_add (G.property.reg _ hx) (show ContDiffAt ℝ 2 (t • f) x from (hf _ hx).const_smul t),Hess_smul (hf _ hx),
      map_add,map_smul,he x hx,smul_zero,add_zero]
  intro x hx
  have hl : Hess (G.val+t • f) x = Hess G.val x := h hx
  rw [Hess_add (G.property.reg _ hx) (show ContDiffAt ℝ 2 (t • f) x from (hf _ hx).const_smul t),Hess_smul (hf _ hx)] at hl
  exact (smul_eq_zero.mp (add_eq_left.mp hl)).resolve_left ht.ne'

end CapillaryLp

