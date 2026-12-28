import CapillaryLp.JetProduct
import CapillaryLp.RankEquation

/-! # Variation of a vector at a lower contact with the Hessian -/
noncomputable section

open Set Metric Filter Topology
open scoped RealInnerProductSpace ContDiff

namespace CapillaryLp

variable {n : ℕ} {R : ℝ} {u v : E n → ℝ} {x y : E n}


variable {k : ℕ} {a b : E n} {d q θ : ℝ} {φ f s ψ : E n → ℝ}

theorem Jet.minimum {g : ℝ → ℝ} {a b : ℝ} (hj : Jet g a b) (hm : IsLocalMin g 0) :
    0 ≤ b :=
  second_nonneg_right hj.second hm.deriv_eq_zero
    (hj.diff.mono fun _ ht => ht.hasDerivAt)
    (hm.filter_mono nhdsWithin_le_nhds)

theorem variation_jet (hu : ContDiffAt ℝ 4 u x) (a b c : E n) :
    Jet (fun t => D2 u (x+t • b) (a+t • c) (a+t • c))
      (D3 u x b a a + D2 u x c a + D2 u x a c)
      (D4 u x b b a a + 4 * D3 u x b a c + 2 * D2 u x c c) := by
  have he := ((Jet.along (cd4_D2 hu) b).clm (Jet.line a c)).clm (Jet.line a c)
  have hc := cd4_to3 hu
  simp [DD,D3,D4] at he ⊢
  convert he using 1
  have hs := D3_right hc b c a
  unfold D3 at hs
  rw [hs]
  ring


def directionForm (a : E n) (x : E n) := D2 w x a a

theorem directionForm_cd (x a : E n) : ContDiffAt ℝ 2 (directionForm a) x :=
  cd4_pair (w_cd4 x) a a

theorem directionForm_D (x a b : E n) : fderiv ℝ (directionForm a) x b = D3 w x b a a :=
  D_pair (w_cd3 x) b a a

theorem pair_D2 (hu : ContDiffAt ℝ 4 u x) (a b : E n) :
    D2 (fun z => D2 u z a a) x b b = D4 u x b b a a :=
  D2_linear (pairOf a a) (cd4_D2 hu) b b

theorem test_jet (hp : ContDiffAt ℝ 2 ψ x) (a b c : E n) :
    ∃ r, Jet (fun t => ψ (x+t • b) * D2 w (x+t • b) (a+t • c) (a+t • c)) r
      (D2 (ψ * directionForm a) x b b +
        4 * (fderiv ℝ ψ x b * D2 w x a c + ψ x * D3 w x b a c) +
        2 * ψ x * D2 w x c c) := by
  have he := (Jet.along hp b).mul (variation_jet (w_cd4 x) a b c)
  simp only [zero_smul,add_zero] at he
  refine ⟨fderiv ℝ ψ x b * D2 w x a a + ψ x * (D3 w x b a a + D2 w x a c + D2 w x a c),?_⟩
  have hd : D2 (ψ * directionForm a) x b b =
      ψ x * D2 (directionForm a) x b b + fderiv ℝ ψ x b * fderiv ℝ (directionForm a) x b +
      (fderiv ℝ ψ x b * fderiv ℝ (directionForm a) x b + D2 ψ x b b * directionForm a x) :=
    D2_mul hp (directionForm_cd x a) b b
  rw [hd,directionForm_D,show D2 (directionForm a) x b b = _ from pair_D2 (w_cd4 x) a b,
    directionForm]
  have hs : D2 w x c a = D2 w x a c := ((w_cd2 x).isSymmSndFDerivAt (by simp)).eq c a
  rw [hs] at he
  convert he using 1
  simp only [DD,D2]
  ring

structure LowerTest (u ψ : E n → ℝ) (x a : E n) : Prop where
  smooth : ContDiffAt ℝ 2 ψ x
  nonneg : 0 ≤ ψ x
  unit : ‖a‖ = 1
  contact : D2 u x a a = ψ x * D2 w x a a
  bound : ∀ᶠ y in 𝓝 x, ∀ b : E n, ψ y * D2 w y b b ≤ D2 u y b b

namespace LowerTest

theorem ne (h : LowerTest u ψ x a) : a ≠ 0 :=
  norm_pos_iff.mp (by rw [h.unit]; norm_num)

theorem variation (h : LowerTest u ψ x a) (hu : ContDiffAt ℝ 4 u x) (b c : E n) :
    0 ≤ D4 u x b b a a - D2 (ψ * directionForm a) x b b +
      4 * (D3 u x b a c - ψ x * D3 w x b a c - fderiv ℝ ψ x b * D2 w x a c) +
      2 * (D2 u x c c - ψ x * D2 w x c c) := by
  have ht : Tendsto (fun t : ℝ => x+t • b) (𝓝 0) (𝓝 x) := by
    simpa using (line_deriv x b 0).continuousAt.tendsto
  obtain ⟨_,hj⟩ := test_jet h.smooth a b c
  have he := (variation_jet hu a b c).sub hj
  have hv := he.minimum (by
    filter_upwards [ht.eventually h.bound] with t hp
    simp only [zero_smul,add_zero,h.contact,sub_self]
    exact sub_nonneg.mpr (hp _))
  linarith only [hv]

theorem grad (h : LowerTest u ψ x a) (hu : ContDiffAt ℝ 3 u x) (b : E n) :
    D3 u x b a a = fderiv ℝ ψ x b * D2 w x a a + ψ x * D3 w x b a a := by
  let g (y : E n) := D2 u y a a
  have hm : IsLocalMin (g-ψ * directionForm a) x := by
    filter_upwards [h.bound] with z hz
    simpa [g,h.contact,directionForm] using sub_nonneg.mpr (hz a)
  have hd := hm.fderiv_eq_zero
  have hf := cd2_diff h.smooth
  have hw := cd2_diff (directionForm_cd x a)
  unfold g at hd
  rw [fderiv_sub (D2_diff_pair hu a a) (hf.mul hw),sub_eq_zero] at hd
  rw [← D_pair hu,hd,fderiv_mul hf hw]
  simp [directionForm_D,directionForm]
  ring

end LowerTest

end CapillaryLp
