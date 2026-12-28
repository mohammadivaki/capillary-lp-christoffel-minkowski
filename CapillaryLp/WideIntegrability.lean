import CapillaryLp.WideMixed
import CapillaryLp.DiscriminantUnique

/-! # Integrability of the mixed volume density in Definition 2.3 -/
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

variable {Φ Ψ σ : E (n+1) → ℝ}

variable {a₁ b₁ c₁ : E n} {U : Fin n → E (n+1) → ℝ}


open Matrix
open scoped ENNReal

def IsCapSupport (θ : ℝ) (σ : E (n+1) → ℝ) :=
  ∃ Γ K ν, CapillarySurface θ Γ K ν ∧ EqOn σ (capSupport θ Γ ν) (unitCap n θ)

theorem unitCap_finite (n : ℕ) (θ : ℝ) : μHE[n] (unitCap n θ) < ⊤ := by
  have hc : Isometry (translate (n:=n) θ) := Isometry.of_dist_eq fun a b => by
    simp [translate,dist_eq_norm]
  rw [← hc.euclideanHausdorffMeasure_image,(translated_bijective n θ).image_eq]
  have hs : directions n θ ⊆ sphere 0 1 := fun _ hz => mem_sphere_zero_iff_norm.mpr hz.1
  refine (measure_mono hs).trans_lt ?_
  have h := measure_lt_top (angular (E (n+1))) univ
  rwa [angular_hausdorff,finrank_euclideanSpace_fin,Nat.add_sub_cancel,
    Measure.restrict_apply_univ] at h

theorem IsCapSupport.smooth (hs : IsCapSupport θ σ) (hθ : Angle θ) :
    ContDiffOn ℝ ∞ σ (unitCap n θ) := by
  obtain ⟨_,_,_,h,he⟩ := hs
  exact (support_smooth h hθ).congr he

theorem IsCapSupport.tensor (hs : IsCapSupport θ σ) (hθ : Angle θ) :
    ∃ Y : E n → E (n+1), Continuous (secondForm Y stereo) ∧
      ∀ x ∈ disk n (radius θ), roundTensor θ σ x = secondForm Y stereo x ∧
      (secondForm Y stereo x).PosDef := by
  obtain ⟨Γ,K,ν,hΓ,he⟩ := hs
  obtain ⟨Y,h⟩ := parametrization hΓ hθ
  have hh : EqOn (patchSupport Y) (σ ∘ modelPoint θ) (disk n (radius θ)) :=
    (patch_pull h hΓ hθ).trans fun _ hx => (he ((model_bijective n hθ).mapsTo hx)).symm
  have hc : C2 (radius θ) (patchSupport Y) := fun _ _ =>
    (patchSupport_smooth h.smoothY).contDiffAt.of_le (by simp)
  refine ⟨Y,h.second_cont,fun x hx => ⟨?_,h.second_pos hx⟩⟩
  ext i j
  rw [roundTensor,Matrix.of_apply,roundTauWithin_eq h.positive hx hc hh,
    patch_tau h.positive hx h.smoothY (fun _ hz a => (h.orthogonal hz a).1),
    secondForm,pairMatrix_apply]

theorem roundIndex_cont (n : ℕ) (hθ : Angle θ) :
    ContinuousOn (roundIndex θ) (unitCap n θ) :=
  fun _ hq => (project_on_cap hθ hq).2.2.continuousAt.continuousWithinAt

theorem IsCapSupport.radii (hs : IsCapSupport θ σ) (hθ : Angle θ) :
    ContinuousOn (radiiMatrix θ σ) (unitCap n θ) ∧
      ∀ q ∈ unitCap n θ, (radiiMatrix θ σ q).PosDef := by
  obtain ⟨Y,hY,he⟩ := hs.tensor hθ
  refine ⟨(hY.comp_continuousOn (roundIndex_cont n hθ)).congr fun _ hq =>
    (he _ (project_on_cap hθ hq).1).1,fun q hq => ?_⟩
  have ⟨hh,hp⟩ := he _ (project_on_cap hθ hq).1
  unfold radiiMatrix roundIndex
  rwa [hh]

theorem metricMatrix_cont (n : ℕ) (hθ : Angle θ) :
    ContinuousOn (metricMatrix θ) (unitCap n θ) :=
  (pairMatrix_cont ((stereo_smooth n).continuous_fderiv (by simp))
    ((stereo_smooth n).continuous_fderiv (by simp))).comp_continuousOn (roundIndex_cont n hθ)

theorem mixedTerm_cont (hθ : Angle θ) (hU : ∀ i, IsCapSupport θ (U i)) :
    ContinuousOn (mixedTerm θ U) (unitCap n θ) := by
  have hc := mixed_cont (A:=fun q i => radiiMatrix θ (U i) q)
    (fun i => ((hU i).radii hθ).1)
  exact (hc.div (continuous_id.matrix_det.comp_continuousOn (metricMatrix_cont n hθ)) (fun q _ => (metricMatrix_pos θ q).det_pos.ne')).congr
    fun q _ => discriminant_raised (metricMatrix_pos θ q) _

theorem mixedTerm_polarization (hθ : Angle θ) (hU : ∀ i, IsCapSupport θ (U i))
    (hq : q ∈ unitCap n θ) {Q : (Fin n → SymmetricMatrix n) → ℝ} (hQ : PolarizesDet Q) :
    mixedTerm θ U q = Q (fun i =>
      ⟨raised (metricMatrix θ q) (radiiMatrix θ (U i) q),
       raised_symm _ (((hU i).radii hθ).2 _ hq).isHermitian⟩) := by
  rw [hQ.unique (symmetricDiscriminant_polarizes n)]
  rfl

theorem mixedTerm_integrable (hθ : Angle θ) (hσ : IsCapSupport θ σ)
    (hU : ∀ i, IsCapSupport θ (U i)) :
    IntegrableOn (fun q => σ q * mixedTerm θ U q) (unitCap n θ) μHE[n] := by
  have hm := unitCap_finite n θ
  let : IsFiniteMeasure ((μHE[n] : Measure (E (n+1))).restrict (unitCap n θ)) :=
    ⟨by rwa [Measure.restrict_apply_univ]⟩
  have hc := ((hσ.smooth hθ).continuousOn.mul (mixedTerm_cont hθ hU)).integrableOn_compact
    (μ:=(μHE[n] : Measure (E (n+1))).restrict (unitCap n θ)) (unitCap_compact n hθ)
  rwa [IntegrableOn,Measure.restrict_restrict (unitCap_compact n hθ).measurableSet,
    inter_self] at hc


end Wide

end CapillaryLp

