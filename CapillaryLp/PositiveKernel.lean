import CapillaryLp.MixedLinear

/-! # Injectivity of the linearization for the positive exponent -/
noncomputable section

open Set Metric Filter Topology
open scoped RealInnerProductSpace ContDiff

namespace CapillaryLp

variable {n : ℕ} {R : ℝ} {u v : E n → ℝ} {x y : E n}

open MeasureTheory ConvexBody Matrix Function

variable {g : E n → ℝ} {k : ℕ}

variable {W : E n → ℝ} {a : ℝ}

theorem mixed_kernel_positive (hR : 0 < R) (hk : 1 ≤ k) (hkn : k ≤ n)
    (hu : Cap R u) (hp : Positive R u) (hw : Cap R W) (hv : C2 R v) (hr : Robin R v)
    (ha : 0 < a) (ha' : a < 1)
    (he : ∀ x ∈ disk n R,
      u x * mixedVariation k u W v x = a * v x * mixedHess k u W x) :
    EqOn v 0 (disk n R) := by
  obtain ⟨t,ht,htc,htp⟩ := hu.perturb hp hv hr
  obtain ⟨hm,hl,hs,hf⟩ := mixedVariation_properties hR hk hkn hu hw hu htc hp htp
  rw [mixedVariation_left hk hkn] at hm hs hf
  have heq : EqOn (u+t • v) u (disk n R) := by
    refine integral_pair_rigidity hR hu.reg.cont htc.reg.cont hm hl hp
      (fun x hx => mixedHess_pos hu hw k hx) ha ha' hs hf ?_
    intro x hx
    rw [mixedVariation_add hu.reg hv t hx,mixedVariation_left hk hkn,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    linarith only [congrArg (fun z => t * z) (he x hx)]
  intro x hx
  have hh : u x + t * v x = u x := heq hx
  exact (mul_eq_zero.mp (add_eq_left.mp hh)).resolve_left ht.ne'

/-- The factor multiplying the zeroth order term ranges from 0 to k. -/
theorem linear_kernel_positive (hR : 0 < R) (hk : 1 ≤ k) (hkn : k ≤ n)
    (hu : Cap R u) (hp : Positive R u) (hw : Cap R W) (hv : C2 R v) (hr : Robin R v)
    (ha : 0 < a) (ha' : a < k)
    (he : ∀ x ∈ disk n R,
      (k:ℝ) * mixedVariation k u W v x - a * (mixedHess k u W x / u x) * v x = 0) :
    EqOn v 0 (disk n R) := by
  have hk' := ha.trans ha'
  refine mixed_kernel_positive hR hk hkn hu hp hw hv hr (div_pos ha hk')
    ((div_lt_one hk').mpr ha') ?_
  intro x hx
  have hp' := hp x hx
  have hl := he x hx
  field_simp at hl ⊢
  linarith only [hl]


end CapillaryLp

