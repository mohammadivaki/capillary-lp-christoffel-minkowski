import CapillaryLp.AFEven

/-! # Characterization of equality by homothety and horizontal translation -/
noncomputable section

open Set Metric Filter Topology
open scoped RealInnerProductSpace ContDiff

namespace CapillaryLp

variable {n : ℕ} {R : ℝ} {u v : E n → ℝ} {x y : E n}

open MeasureTheory ConvexBody Matrix

variable {g f l m U W : E n → ℝ} {a b c t : ℝ} {k : ℕ}

variable {X : Fin n → Caps (n+1) R} {A B V : Caps (n+1) R}

theorem mixedPair_scaled (X : Fin n → Caps (n+1) R) (V : Caps (n+1) R)
    (h : ∀ x ∈ disk (n+1) R, Hess B.val x = c • Hess A.val x) :
    mixedPair X V B = c * mixedPair X V A := by
  unfold mixedPair mixedIntegral
  rw [← integral_const_mul]
  refine setIntegral_congr_fun (disk_compact _ _).measurableSet fun x hx => ?_
  rw [← mixedFirst_apply,← mixedFirst_apply,h _ hx,map_smul,smul_eq_mul,mul_left_comm]

theorem mixed_af_iff (hR : 0 < R)
    {X : Fin (n+1) → Caps (n+2) R} {A B : Caps (n+2) R} :
    mixedPair X A A * mixedPair X B B = mixedPair X A B ^ 2 ↔
      ∃ (c : ℝ) (L : E (n+2) →L[ℝ] ℝ), 0 < c ∧
        EqOn B.val (c • A.val + ⇑L) (disk (n+2) R) := by
  refine ⟨mixed_af_equality hR,?_⟩
  rintro ⟨c,L,hc,he⟩
  have ha := A.property.smul hc
  have hl : C2 R (⇑L) := fun _ _ => L.contDiff.contDiffAt
  have hh : C2 R (c • A.val + ⇑L) := fun _ hx => (ha.reg _ hx).add (hl _ hx)
  have hd (x) (hx : x ∈ disk (n+2) R) : Hess B.val x = c • Hess A.val x := by
    rw [disk_Hess_eq hR B.property.reg hh he hx,Hess_add (ha.reg _ hx) (hl _ hx),linear_hess,
      add_zero,Hess_smul (A.property.reg _ hx)]
  rw [mixedPair_scaled X B hd,mixedPair_comm hR X B A,mixedPair_scaled X A hd]
  ring

theorem af_homothety_iff (hR : 0 < R) (A B : Caps (n+2) R)
    (X : Fin (n+1) → Caps (n+2) R) :
    mixedVolume (Fin.cons (solid R A.val)
      (Fin.cons (solid R A.val) (fun i => solid R (X i).val))) *
    mixedVolume (Fin.cons (solid R B.val)
      (Fin.cons (solid R B.val) (fun i => solid R (X i).val))) =
    mixedVolume (Fin.cons (solid R A.val)
      (Fin.cons (solid R B.val) (fun i => solid R (X i).val))) ^ 2 ↔
      ∃ (c : ℝ) (L : E (n+2) →L[ℝ] ℝ), 0 < c ∧
        EqOn B.val (c • A.val + ⇑L) (disk (n+2) R) := by
  rw [← mixed_af_iff (X:=X) hR]
  simp only [mixedPair_cons hR]
  rw [mul_mul_mul_comm,mul_pow,← sq,mul_right_inj' (by positivity)]

end CapillaryLp

