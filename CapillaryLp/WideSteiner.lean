import CapillaryLp.WideIntegral

/-! # The local Steiner formula for all contact angles in (0, π) -/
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

variable {Z : E n → E (n+1)}

variable {j : ℕ} {u₀ : Space n}

theorem lemma_2_6 (h₀ : 0 < θ) (hπ : θ < Real.pi) (h : CapillarySurface θ Γ K ν)
    (hW : MeasurableSet W) (hr : 0 < r) :
    volume.real (surfaceLayer θ Γ ν W r) =
      ∑ j ∈ Finset.range (n+1), r^(n+1-j) / (n+1-j:ℝ) *
        ∫ q in Γ ∩ translatedNormal θ ν ⁻¹' W, surfaceWeight θ Γ ν (n-j) q ∂μHE[n] := by
  have hθ : Angle θ := ⟨h₀,hπ⟩
  obtain ⟨Y,g⟩ := parametrization h hθ
  have hm := patch_measurable g θ hW
  have hJ := integral_image_eq_integral_abs_det_fderiv_smul (volume.prod volume)
    (f:=sweepMap θ Y stereo) (f':=fderiv ℝ (sweepMap θ Y stereo))
    (hm.prod (measurableSet_Ioo (a:=(0:ℝ)) (b:=r)))
    (fun p _ => ((sweep_smooth g θ).differentiable (by simp) p).hasFDerivAt.hasFDerivWithinAt)
    ((sweep_injective h hθ g).mono (Set.prod_mono patch_subset Ioo_subset_Ioi_self)) (fun _ => (1:ℝ))
  rw [setIntegral_const,smul_eq_mul,mul_one] at hJ
  simp only [smul_eq_mul,mul_one] at hJ
  rw [surface_layer h g,measureReal_def,ambient_volume,← measureReal_def]
  refine hJ.trans ?_
  rw [integrate_layer g hθ hW hr,← Finset.sum_range_reflect]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hj' := Finset.mem_range.mp hj
  rw [Nat.add_sub_cancel,show n-j+1 = n+1-j by omega,Nat.cast_sub (by omega : j ≤ n)]
  ring

end Wide

end CapillaryLp

