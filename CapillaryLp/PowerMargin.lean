import CapillaryLp.WeakPower

/-! # The uniform positive margin in the equation of Section 6 -/
noncomputable section

open Set Metric Filter Topology
open scoped RealInnerProductSpace ContDiff

namespace CapillaryLp

variable {n : ℕ} {R : ℝ} {u v : E n → ℝ} {x y : E n}

variable {S T Ω : Set (E n)} {F G : E n → E n} {f g : E n → ℝ} {θ : ℝ} {k : ℕ}

open MeasureTheory

variable {p : ℝ} {φ s : E n → ℝ} {Γ : Set (E (n+1))} {X : E n → Space n}

open scoped NNReal
variable {α B C : ℝ≥0} {J : Set ℝ} {Q : ℝ → ℝ} {Φ : ℝ → E n → ℝ}
  {q : ℝ} {m i : ℕ}

def threshold (k : ℕ) (p : ℝ) (φ : E n → ℝ) (c : ℝ) (z : ℝ × E n) :=
  c ^ (z.1-1) * psi k p φ z.1 z.2

theorem threshold_min (hR : 0 < R) (hφ : Smooth R φ) (hpos : Positive R φ)
    (hp : 1 ≤ p) {c : ℝ} (hc : 0 < c) (k : ℕ) :
    ∃ δ : ℝ, 0 < δ ∧ IsLeast (threshold k p φ c '' (Icc 1 p ×ˢ disk n R)) (2*δ) := by
  let S := Icc 1 p ×ˢ disk n R
  have hn : S.Nonempty := ⟨(1,0),left_mem_Icc.mpr hp,zero_mem_disk _ hR.le⟩
  have hf : ContinuousOn (threshold k p φ c) S := by
    intro z hz
    have hh : ContinuousAt (fun v : ℝ × E n => c ^ (v.1-1)) z :=
      continuousAt_const.rpow (continuousAt_fst.sub continuousAt_const) (Or.inl hc.ne')
    exact (hh.mul (psi_joint hφ hpos k p z.1 hz.2).continuousAt).continuousWithinAt
  obtain ⟨z,hz,hmin⟩ := (isCompact_Icc.prod (disk_compact n R)).exists_isMinOn hn hf
  have h : 0 < threshold k p φ c z := mul_pos (Real.rpow_pos_of_pos hc _)
    (psi_pos hpos k p z.1 _ hz.2)
  refine ⟨_,half_pos h,?_⟩
  rw [mul_div_cancel₀ _ (two_ne_zero : (2:ℝ) ≠ 0)]
  exact ⟨mem_image_of_mem _ hz,by rintro _ ⟨_,hy,rfl⟩; exact hmin hy⟩

theorem section_6_margin (hk : 1 ≤ k) (hkn : k < n) (hp : 1 < p) (hpk : p < k+1)
    (hθ : Acute θ) (hφ : Admissible θ k p φ) :
    ∃ (c δ : ℝ) (B : ℝ≥0), 0 < c ∧ 0 < δ ∧ 0 < B ∧
      IsLeast (threshold k p φ c '' (Icc 1 p ×ˢ disk n (Real.tan θ))) (2*δ) ∧
      ∀ q ∈ Icc 1 p, ∀ s, WeakSupport θ k q (psi k p φ q) s →
        (∀ α : ℝ≥0, α ≤ 1 → DerivativeBounds (Real.tan θ) α B 4 s) ∧
        ∀ x ∈ disk n (Real.tan θ), c < 2*s x ∧ (tauMat s x).PosDef ∧ δ < sigma k (lift s) x := by
  obtain ⟨c,M,B,hc,_,hb,he⟩ := section_6_estimates hk hkn hp hpk hθ hφ 4
  obtain ⟨δ,hδ,hl⟩ := threshold_min hθ.tan_pos hφ.smooth hφ.pos hp.le hc k
  refine ⟨c,δ,B,hc,hδ,hb,hl,fun q hq s hs => ?_⟩
  obtain ⟨hm,hd,_,hf⟩ := he q hq s hs
  refine ⟨hf,fun x hx => ⟨by linarith [(hm _ hx).1],hd _ hx,?_⟩⟩
  have hu := hs.solves hθ hk hkn hq.1 (hφ.power hk hp.le hq.1)
  have heq := hl.2 (mem_image_of_mem (threshold k p φ c)
    (show (q,x) ∈ Icc 1 p ×ˢ disk n (Real.tan θ) from ⟨hq,hx⟩))
  rw [hu.eqn x hx,support_lift]
  exact (show δ < 2*δ by linarith).trans_le (heq.trans
    (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow hc.le (hm _ hx).1 (sub_nonneg.mpr hq.1))
      (psi_pos hφ.pos k p q x hx).le))

end CapillaryLp

