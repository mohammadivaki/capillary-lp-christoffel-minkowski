import CapillaryLp.RankSpectrum

/-! # Theorem 5.1. Positivity of every principal radius -/
noncomputable section

open Set Metric Filter Topology
open scoped RealInnerProductSpace ContDiff

namespace CapillaryLp

variable {n : ℕ} {R : ℝ} {u v : E n → ℝ} {x y : E n}

open Matrix
open scoped Matrix.Norms.Elementwise


variable {k : ℕ} {a b : E n} {d q θ : ℝ} {φ f s ψ : E n → ℝ}


theorem rank_equation (hR : 0 < R) (hk : 1 ≤ k) (hkn : k < n) (hq : 1 ≤ q)
    (hφ : Positive R φ) (hf : ConvexDatum R (lift (transform k q φ)))
    (hu : C4 R u) (hp : Positive R u) (hc : ConvexRobin R u)
    (he : ∀ x ∈ disk n R, sigma k u x = support u x ^ (q-1) * φ x) :
    RankEquation R k ((q-1)/k) (lift (transform k q φ)) u := by
  have ha (x) (hx : x ∈ disk n R) :=
    reciprocal_equation hk hkn.le hq (hφ x hx) (hp x hx) (he x hx)
  exact ⟨hR,hk,hkn,div_nonneg (sub_nonneg.mpr hq) (Nat.cast_nonneg _),hf,hu,hp,hc,
    fun x hx => (ha x hx).1,fun x hx => (ha x hx).2⟩

open scoped MatrixOrder in
theorem raised_pos {A B : Mat n} (ha : A.PosDef) (hb : B.PosDef) : (raised B A).PosDef := by
  let S := CFC.sqrt B⁻¹
  have hs : S.IsHermitian := (CFC.sqrt_nonneg _).posSemidef.isHermitian
  have he : S * S = B⁻¹ := CFC.sqrt_mul_sqrt_self _ hb.inv.posSemidef.nonneg
  have hi : Function.Injective S.mulVec := by
    intro x y h
    apply hb.inv.mulVec_injective
    rw [← he,← mulVec_mulVec,← mulVec_mulVec,h]
  have hp := ha.conjTranspose_mul_mul_same hi
  rw [hs.eq] at hp
  exact hp

theorem lift_convex (hθ : Acute θ) (hs : C3 (Real.tan θ) s)
    (hc : ∀ x ∈ disk n (Real.tan θ), ∀ b, 0 ≤ tau s x b b)
    (hr : ∀ x, ‖x‖ = Real.tan θ →
      fderiv ℝ s x (mu (Real.tan θ) x) = Real.cot θ * s x) :
    ConvexRobin (Real.tan θ) (lift s) where
  reg := fun _ hx => cd_lift (hs _ hx)
  robin := by
    intro x hx
    apply (mu_iff hθ.tan_pos (hs.c2.diff (mem_disk.mpr hx.le))).mp
    rw [hr x hx,Real.cot_eq_cos_div_sin,Real.tan_eq_sin_div_cos,inv_div]
  nn := by
    intro x hx b
    have hh := hc x hx b
    rwa [tau_eq (hs.c2 x hx),le_div_iff₀ (w_pos x),zero_mul] at hh

/-- The assertion holds for all the eigenvalues, in particular for the smallest one. -/
theorem theorem_5_1 (hθ : Acute θ) (hk : 1 ≤ k) (hkn : k < n) (hq : 1 ≤ q)
    (hφ : C2 (Real.tan θ) φ) (hp : Positive (Real.tan θ) φ)
    (hf : ∀ x ∈ disk n (Real.tan θ), ∀ a, 0 ≤ tau (transform k q φ) x a a)
    (hb : ∀ x, ‖x‖ = Real.tan θ →
      fderiv ℝ (transform k q φ) x (mu (Real.tan θ) x) ≤ Real.cot θ * transform k q φ x)
    (hs : C4 (Real.tan θ) s) (hpos : Positive (Real.tan θ) s)
    (hc : ∀ x ∈ disk n (Real.tan θ), ∀ a, 0 ≤ tau s x a a)
    (hr : ∀ x, ‖x‖ = Real.tan θ →
      fderiv ℝ s x (mu (Real.tan θ) x) = Real.cot θ * s x)
    (he : ∀ (x : E n) (hx : x ∈ disk n (Real.tan θ)),
      eigenEsymm (raised (gMat x) (tauMat s x))
        (raised_symm _ (tauMat_symm (hs.c3.c2 x hx))) k = s x ^ (q-1) * φ x) :
    ∀ (x : E n) (hx : x ∈ disk n (Real.tan θ)) (i : Fin n),
      0 < (raised_symm (gMat x) (tauMat_symm (hs.c3.c2 x hx))).eigenvalues i := by
  have hd := datum_of_spherical hθ (fun x hx => cd_transform (hφ x hx) (hp x hx) _ _)
    (fun x hx => Real.rpow_pos_of_pos (hp x hx) _) hf hb
  have hu : C4 (Real.tan θ) (lift s) := fun _ hx => cd_lift (hs _ hx)
  have he' : ∀ y ∈ disk n (Real.tan θ),
      sigma k (lift s) y = support (lift s) y ^ (q-1) * φ y := by
    intro y hy
    rw [← sigma_eigen (hu.c3.c2 _ hy) hkn.le]
    simpa only [support_lift] using he y hy
  have h := rank_equation hθ.tan_pos hk hkn hq hp hd hu (fun x hx =>
    mul_pos (w_pos x) (hpos x hx)) (lift_convex hθ hs.c3 hc hr) he'
  have hh : Cap (Real.tan θ) (lift s) := by
    apply h.cap_of_log
    intro x hx
    have hm := mem_disk.mpr hx.le
    have hcont := (hφ x hm).continuousAt
    rw [show (Real.tan θ)⁻¹ = Real.cot θ by
          rw [Real.cot_eq_cos_div_sin,Real.tan_eq_sin_div_cos,inv_div],
        h.conormal_log_phi hq hcont (hp x hm) hx,h.log_phi_iff hq hcont (hp x hm) hx]
    exact hb x hx
  intro x hx i
  have hn : 0 ≤ leastRadius (lift s) x := (h.leastRadius_lower hx).mpr (by
    simpa only [zero_mul] using h.convex.nn x hx)
  have hl : 0 < leastRadius (lift s) x := lt_of_le_of_ne hn (fun hz =>
    (h.leastRadius_zero_iff hx).mp hz.symm (hh.pos x hx))
  exact hl.trans_le ((h.leastRadius_eigen hx (hs.c3.c2 x hx)).2 ⟨i,rfl⟩)

end CapillaryLp

