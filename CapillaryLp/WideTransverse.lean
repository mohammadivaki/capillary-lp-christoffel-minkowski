import CapillaryLp.SignTransfer

/-! # The capillary offset preserves the side of the supporting plane -/
noncomputable section

open Set Metric Filter Topology
open scoped RealInnerProductSpace ContDiff

namespace CapillaryLp

variable {n : ℕ} {R : ℝ} {u v : E n → ℝ} {x y : E n}

variable {S T Ω : Set (E n)} {F G : E n → E n} {f g : E n → ℝ} {θ : ℝ} {k : ℕ}

open MeasureTheory

variable {p : ℝ} {φ s : E n → ℝ} {Γ : Set (E (n+1))} {X : E n → Space n}

variable {K : Solid (n+1)} {q d e₀ : E (n+1)} {ν : E (n+1) → E (n+1)}

variable {Y : E n → E (n+1)}

open scoped Pointwise

variable {r t : ℝ} {W : Set (E (n+1))}

namespace Wide

variable {a b z w₀ : E (n+1)} {c : ℝ} {D : Set (E (n+1))}

open Steiner

variable {C : SurfaceChart Γ ν q}

theorem inward (h : CapillarySurface θ Γ K ν) (hθ : Angle θ)
    (hq : q ∈ Γ ∩ ground n) (C : SurfaceChart Γ ν q) :
    ∃ a : E n, 0 < ⟪fderiv ℝ C.X C.center a,vertical n⟫ ∧
      0 < ⟪fderiv ℝ C.N C.center a,vertical n⟫ := by
  let v := vertical n - Real.cos θ • ν q
  have hd := h.unit _ hq.1
  have he := h.angle _ hq
  have ho : ⟪v,ν q⟫ = 0 := by
    unfold v
    rw [inner_sub_left,real_inner_comm (ν q),real_inner_smul_left,he,
      real_inner_self_eq_norm_sq,hd,one_pow,mul_one,sub_self]
  obtain ⟨a,ha⟩ := tangent_range hd C.inj_X C.tangent ho
  have hp : 0 < ⟪fderiv ℝ C.X C.center a,vertical n⟫ := by
    rw [ha]
    unfold v
    rw [inner_sub_left,real_inner_smul_left,he,real_inner_self_eq_norm_sq,vertical_unit]
    nlinarith [hθ.lower,hθ.upper]
  have hn : a ≠ 0 := by rintro rfl; simp at hp
  have hs := C.second _ hn
  rw [ha] at hs
  unfold v at hs
  rw [inner_sub_left,real_inner_smul_left,real_inner_comm (fderiv ℝ C.N _ a) (ν q),
    C.tangentN,mul_zero,sub_zero,real_inner_comm] at hs
  exact ⟨_,hp,hs⟩

theorem height_below (h : CapillarySurface θ Γ K ν) (hθ : Angle θ) (hq : q ∈ Γ)
    (C : SurfaceChart Γ ν q) :
    ∀ᶠ y in 𝓝 C.center, ⟪C.X y,vertical n⟫ < 0 → ⟪C.N y,vertical n⟫ < Real.cos θ := by
  rcases (h.above hq).eq_or_lt with he|he
  · obtain ⟨a,hx,hn⟩ := inward h hθ ⟨hq,he.symm⟩ C
    have hc : ContDiffAt ℝ 1 C.X C.center := C.smoothX.of_le (by simp)
    have hg : ContDiffAt ℝ 1 (fun y => ⟪C.N y,vertical n⟫) C.center :=
      (C.smoothN.of_le (by simp)).inner ℝ contDiffAt_const
    refine sign_near (v:=a) ((hc.eventually (by simp)).mono fun _ hz =>
      hz.continuousAt.inner continuousAt_const) hg ?_ ?_ ?_
    · rwa [fderiv_inner_fixed (C.smoothN.differentiableAt (by simp))]
    · have hp := rise_along (hc.differentiableAt one_ne_zero) hx
      rwa [C.base,← he] at hp
    · filter_upwards [C.cut] with z hz
      intro hz'
      have hm := hz (le_of_eq hz'.symm)
      rw [hm.2]
      exact h.angle _ ⟨hm.1,hz'⟩
  · filter_upwards [C.interior_patch he] with z hz
    exact fun hn => ((h.above hz.1).not_gt hn).elim

def chartOffset (C : SurfaceChart Γ ν q) (θ t : ℝ) (y : E n) :=
  C.X y + t • (C.N y - Real.cos θ • vertical n)

theorem chart_cut (h : CapillarySurface θ Γ K ν) (hθ : Angle θ) (ht : 0 ≤ t) (hq : q ∈ Γ)
    (C : SurfaceChart Γ ν q) :
    ∀ᶠ y in 𝓝 C.center, chartOffset C θ t y ∈ upperHalf n →
      C.X y ∈ Γ ∧ C.N y = ν (C.X y) := by
  filter_upwards [height_below h hθ hq C,C.cut] with y hy hc
  intro hh
  apply hc
  change 0 ≤ ⟪C.X y,vertical n⟫
  by_contra! hneg
  change 0 ≤ ⟪chartOffset C θ t y,vertical n⟫ at hh
  rw [chartOffset,inner_add_left,real_inner_smul_left,inner_sub_left,real_inner_smul_left,
    real_inner_self_eq_norm_sq,vertical_unit,one_pow,mul_one] at hh
  exact (add_neg_of_neg_of_nonpos hneg (mul_nonpos_of_nonneg_of_nonpos ht
    (sub_nonpos.mpr (hy hneg).le))).not_ge hh


end Wide

end CapillaryLp

