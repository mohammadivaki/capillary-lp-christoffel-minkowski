import CapillaryLp.SurfaceMeasure

/-! # Remark 2.8 for an arbitrary strictly convex capillary hypersurface -/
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

variable {j : ℕ} {L : Module.End ℝ (E n)}

open Steiner
open scoped ENNReal

theorem normal_push (h : CapillarySurface θ (sheet R u) K ν)
    (hu : Cap R u) (he : ∀ x ∈ disk n R, ν (position u x) = direction x) :
    ((μHE[n] : Measure (E (n+1))).restrict (sheet R u)).map ν =
      push R direction (areaDensity u) := by
  ext W hW
  have hm := ((direction_meas n).measurable hW).inter (disk_compact n R).measurableSet
  have ht : ν ⁻¹' W ∩ sheet R u = position u '' (direction ⁻¹' W ∩ disk n R) := by
    ext q
    constructor
    · rintro ⟨hw,x,hx,rfl⟩
      rw [mem_preimage,he _ hx] at hw
      exact ⟨x,⟨hw,hx⟩,rfl⟩
    · rintro ⟨x,⟨hw,hx⟩,rfl⟩
      exact ⟨by rw [mem_preimage,he _ hx]; exact hw,_,hx,rfl⟩
  have hh := lintegral_normDet_fderiv_eq_euclideanHausdorffMeasure_image hm
    (fun x hx => position_diff (hu.reg x hx.2)) (fun _ hx => hu.position_immersion hx.2)
    (hu.position_inj.mono inter_subset_right)
  rw [finrank_euclideanSpace_fin] at hh
  rw [Measure.map_apply_of_aemeasurable (h.normal_cont.aemeasurable h.compact.measurableSet) hW,
    Measure.restrict_apply' h.compact.measurableSet,ht,push_apply (direction_meas n) hW,← hh]
  exact lintegral_congr_ae ((ae_restrict_mem hm).mono fun _ hx =>
    congrArg ENNReal.ofReal (hu.surface_jacobian hx.2))

theorem CapillarySurface.rim_eq (h : CapillarySurface θ (sheet R u) (solid R u) ν)
    (hn : 0 < n) (hR : 0 < R) (hu : Cap R u) :
    sheet R u ∩ ground n = rim R u := by
  rw [← sheet_base_intersection hn hR hu]
  ext q
  exact and_congr_right (fun hq => (and_iff_right (h.mem hq)).symm)

theorem CapillarySurface.rim_cone (h : CapillarySurface θ Γ K ν) (hn : 0 < n)
    (hθ : Acute θ) (hq : q ∈ Γ ∩ ground n) :
    supportingNormals K q =
      {d | ∃ a b : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ d = a • ν q - b • vertical n} := by
  obtain ⟨u,hu,_,rfl,rfl,he⟩ := h.parametrization hθ hn
  rw [h.rim_eq hn hθ.tan_pos hu] at hq
  obtain ⟨x,hx,rfl⟩ := hq
  rw [he x (sphere_subset_closedBall hx),rim_normal_cone hn hθ.tan_pos hu
    (mem_sphere_zero_iff_norm.mp hx)]

theorem CapillarySurface.top_area (h : CapillarySurface θ Γ K ν) (hn : 0 < n)
    (hθ : Acute θ) :
    μHE[n] (Γ ∩ ground n) = 0 ∧ areaMeasure K n =
      ((μHE[n] : Measure (E (n+1))).restrict Γ).map ν +
        μHE[n] ((K : Set (E (n+1))) ∩ ground n) • Measure.dirac (-vertical n) := by
  obtain ⟨u,hu,_,rfl,rfl,he⟩ := h.parametrization hθ hn
  rw [h.rim_eq hn hθ.tan_pos hu,hu.rim_null hn,normal_push h hu he,
    top_area_measure hn hθ.tan_pos hu,← baseFace_area hn hθ.tan_pos hu]
  exact ⟨rfl,rfl⟩

theorem remark_2_8_surface (hn : 0 < n) (hθ : Acute θ) (h : CapillarySurface θ Γ K ν)
    (hk : k ≤ n) :
    capillaryArea θ k K ≪ (μHE[n] : Measure (E (n+1))).restrict (translatedCap n (Real.tan θ)) ∧
    capillaryArea θ k K (zeta (Real.tan θ) '' sphere 0 (Real.tan θ)) = 0 ∧
    capillaryArea θ k K =
      (((areaMeasure K k).restrict (direction '' ball 0 (Real.tan θ))).map
        (shiftDown (Real.tan θ))).withDensity
          (fun q => ENNReal.ofReal (capWeight (Real.tan θ) q)) := by
  obtain ⟨u,hu,_,_,rfl,_⟩ := h.parametrization hθ hn
  rw [capillaryArea_solid hn hθ hu hk]
  exact remark_2_8 hn hθ.tan_pos hu hk


end CapillaryLp

