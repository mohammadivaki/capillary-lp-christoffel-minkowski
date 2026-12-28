import CapillaryLp.PositiveTests

/-! # The first variation at equality in the Alexandrov–Fenchel inequality -/
noncomputable section

open Set Metric Filter Topology
open scoped RealInnerProductSpace ContDiff

namespace CapillaryLp

variable {n : ℕ} {R : ℝ} {u v : E n → ℝ} {x y : E n}

open MeasureTheory ConvexBody Matrix

variable {g f l m U W : E n → ℝ} {a b c t : ℝ} {k : ℕ}

theorem stationary_quadratic {A B C D E F : ℝ} (he : A * B = C ^ 2)
    (h : ∀ᶠ t : ℝ in 𝓝 0, A * (B + t * D + t * (D + t * F)) ≤ (C+t*E)^2) :
    A * D = C * E := by
  let f (t : ℝ) := (C+t*E)^2 - A * (B + t*D + t*(D + t*F))
  have hm : IsLocalMin f 0 := by
    filter_upwards [h] with t ht
    change f 0 ≤ f t
    simpa [f,he] using sub_nonneg.mpr ht
  have hd := hasDerivAt_id' (0:ℝ)
  have hc := ((hd.mul_const E).const_add C).pow 2
  have hb := ((hd.mul_const D).const_add B).add (hd.mul ((hd.mul_const F).const_add D))
  have hz := hm.hasDerivAt_eq_zero (hc.sub (hb.const_mul A))
  norm_num at hz
  linarith

variable {X : Fin n → Caps (n+1) R} {A B V : Caps (n+1) R}

def mixedPair (X : Fin n → Caps (n+1) R) (A B : Caps (n+1) R) :=
  mixedIntegral A.val (Fin.cons B X)

theorem mixedPair_pos (hR : 0 < R) (ha : Positive R A.val) (B : Caps (n+1) R)
    (X : Fin n → Caps (n+1) R) : 0 < mixedPair X A B :=
  integral_pair_positive hR A.property.reg.cont (mixedDensity_cont (Fin.cons B X)) ha
    (fun _ hx => mixedDensity_pos _ hx)

theorem mixedPair_add (X : Fin n → Caps (n+1) R) (A B V : Caps (n+1) R)
    {t : ℝ} (hc : Cap R (B.val+t • V.val)) :
    mixedPair X ⟨B.val+t • V.val,hc⟩ A = mixedPair X B A + t*mixedPair X V A :=
  integral_pair_left B.property.reg.cont V.property.reg.cont (mixedDensity_cont (Fin.cons A X)) t

theorem mixed_stationary (hR : 0 < R) (ha : Positive R A.val) (hb : Positive R B.val)
    (he : mixedPair X A A * mixedPair X B B = mixedPair X A B ^ 2)
    (hv : Positive R V.val) :
    mixedPair X A A * mixedPair X V B = mixedPair X A B * mixedPair X V A := by
  refine stationary_quadratic (F:=mixedPair X V V) he ?_
  filter_upwards [B.property.vary hb V.property.reg V.property.robin] with t ht
  let P : Caps (n+1) R := ⟨B.val+t • V.val,ht.1⟩
  have h₀ : mixedPair X A B = mixedPair X B A := mixed_swap hR _ _ ha hb X
  have h₁ : mixedPair X A P = mixedPair X A B + t * mixedPair X V A := by
    rw [h₀,show mixedPair X A P = mixedPair X P A from mixed_swap hR A P ha ht.2 X]
    exact mixedPair_add X A B V ht.1
  have h₂ : mixedPair X B P = mixedPair X B B + t * mixedPair X V B :=
    (mixed_swap hR B P hb ht.2 X).trans (mixedPair_add X B B V ht.1)
  have h₃ : mixedPair X V P = mixedPair X V B + t * mixedPair X V V := by
    rw [show mixedPair X V B = mixedPair X B V from mixed_swap hR V B hv hb X]
    exact (mixed_swap hR V P hv ht.2 X).trans (mixedPair_add X V B V ht.1)
  have hh : mixedPair X A A * mixedPair X P P ≤ mixedPair X A P ^ 2 :=
    mixed_af hR A P ha ht.2 X
  have h₄ : mixedPair X P P = mixedPair X B P + t * mixedPair X V P :=
    mixedPair_add X P B V ht.1
  rwa [h₁,h₄,h₂,h₃] at hh

end CapillaryLp

