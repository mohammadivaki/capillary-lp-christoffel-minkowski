import CapillaryLp.PositiveKernel
import CapillaryLp.MixedEquality
import CapillaryLp.FlatKernel

/-! # The unshifted kernel and the linearized Robin problem -/
noncomputable section

open Set Metric Filter Topology
open scoped RealInnerProductSpace ContDiff

namespace CapillaryLp

variable {n : ℕ} {R : ℝ} {u v : E n → ℝ} {x y : E n}

open MeasureTheory ConvexBody Matrix Function

variable {g : E n → ℝ} {k : ℕ}

variable {U W : E n → ℝ} {a : ℝ}

theorem mixed_kernel_hessian (hR : 0 < R) (hn : 2 ≤ n) (hk : 1 ≤ k)
    (hU : Cap R U) (hW : Cap R W) (hp : Positive R U) (hq : Positive R W)
    (hv : C2 R v) (hr : Robin R v) (he : ∀ x ∈ disk n R, mixedVariation k U W v x = 0) :
    ∀ x ∈ disk n R, Hess v x = 0 := by
  obtain ⟨m,rfl⟩ : ∃ m, n = m+2 := ⟨n-2,by omega⟩
  obtain ⟨j,rfl⟩ : ∃ j, k = j+1 := ⟨k-1,by omega⟩
  let A : Caps (m+2) R := ⟨U,hU⟩
  let B : Caps (m+2) R := ⟨W,hW⟩
  let X := copies (m+1) j A B
  let g := X 0
  have hg : Positive R g.val := by
    unfold g X copies
    split
    · exact hp
    · exact hq
  obtain ⟨t,ht,htc,htp⟩ := g.property.perturb hg hv hr
  let f : Caps (m+2) R := ⟨g.val + t • v,htc⟩
  have h1 (a : Caps (m+2) R) :
      mixedDensity (Fin.cons a (Fin.cons g (Fin.tail X))) =
        mixedVariation (j+1) U W a.val := by
    rw [show (Fin.cons g (Fin.tail X) : Fin (m+1) → Caps (m+2) R) = X by simp [g]]
    exact (mixedVariation_cons j A B a).symm
  have h2 : EqOn (Hess f.val) (Hess g.val) (disk (m+2) R) := by
    apply mixed_equality hR f g htp hg (Fin.tail X)
    rw [h1,h1]
    intro x hx
    change mixedVariation (j+1) U W (g.val + t • v) x = _
    rw [mixedVariation_add g.property.reg hv t hx,he _ hx,mul_zero,add_zero]
  intro x hx
  have hl : Hess (g.val + t • v) x = Hess g.val x := h2 hx
  rw [Hess_add (g.property.reg _ hx) (show ContDiffAt ℝ 2 (t • v) x from
    contDiffAt_const.smul (hv x hx)),Hess_smul (hv x hx)] at hl
  exact (smul_eq_zero.mp (add_eq_left.mp hl)).resolve_left ht.ne'

theorem linear_kernel_zero (hR : 0 < R) (hn : 2 ≤ n) (hk : 1 ≤ k)
    (hU : Cap R U) (hW : Cap R W) (hp : Positive R U) (hq : Positive R W)
    (hv : C2 R v) (hr : Robin R v) (hv' : EvenOn R v)
    (he : ∀ x ∈ disk n R, mixedVariation k U W v x = 0) : EqOn v 0 (disk n R) :=
  even_flat (by omega) hR hv hr hv' (mixed_kernel_hessian hR hn hk hU hW hp hq hv hr he)

theorem linear_kernel (hR : 0 < R) (hk : 1 ≤ k) (hkn : k < n)
    (hu : Cap R u) (hp : Positive R u) (hw : Cap R W) (hq : Positive R W)
    (hv : C2 R v) (hr : Robin R v) (hv' : EvenOn R v)
    (ha : 0 ≤ a) (ha' : a < k)
    (he : ∀ x ∈ disk n R,
      (k:ℝ) * mixedVariation k u W v x - a * (mixedHess k u W x / u x) * v x = 0) :
    EqOn v 0 (disk n R) := by
  rcases ha.eq_or_lt with heq|hl
  · apply linear_kernel_zero hR (by omega) hk hu hw hp hq hv hr hv'
    intro x hx
    have hh := he x hx
    rw [← heq,zero_mul,zero_mul,sub_zero] at hh
    exact (mul_eq_zero.mp hh).resolve_left (Nat.cast_ne_zero.mpr (by omega))
  · exact linear_kernel_positive hR hk hkn.le hu hp hw hv hr hl ha' he


end CapillaryLp

