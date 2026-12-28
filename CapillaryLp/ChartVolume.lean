import CapillaryLp.ChangeCapChart

/-! # The mixed discriminant agrees in both charts -/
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

open Matrix ConvexBody

variable {A B : Fin n → Mat n} {C : Fin n → Solid (n+1)}


def BodySupport (θ : ℝ) (σ : E (n+1) → ℝ) (K : Solid (n+1)) :=
  ∃ Γ ν, CapillarySurface θ Γ K ν ∧ EqOn σ (capSupport θ Γ ν) (unitCap n θ)

structure AffineSupport (θ : ℝ) (σ : E (n+1) → ℝ) (u : E n → ℝ) : Prop where
  value : EqOn (support u) (pull θ σ) (disk n (Real.tan θ))
  tensor : ∀ x ∈ disk n (Real.tan θ), tauMat (support u) x =
    (changeMatrix x)ᵀ * radiiMatrix θ σ (zeta (Real.tan θ) x) * changeMatrix x

theorem radiiMatrix_congr (hθ : Angle θ) (he : EqOn σ Φ (unitCap n θ)) (hq : q ∈ unitCap n θ) :
    radiiMatrix θ σ q = radiiMatrix θ Φ q := by
  let Ω := disk n (radius θ)
  have he' : EqOn (σ ∘ modelPoint θ) (Φ ∘ modelPoint θ) Ω :=
    fun _ hx => he ((model_bijective n hθ).mapsTo hx)
  have hd : EqOn (fderivWithin ℝ (σ ∘ modelPoint θ) Ω)
      (fderivWithin ℝ (Φ ∘ modelPoint θ) Ω) Ω :=
    fun _ hx => fderivWithin_congr he' (he' hx)
  have hx : roundIndex θ q ∈ Ω := (project_on_cap hθ hq).1
  dsimp only [Ω] at hd hx he'
  ext i j
  simp only [radiiMatrix,roundTensor,Matrix.of_apply,roundTauWithin,
    fderivWithin_congr hd (hd hx),hd hx,he' hx]

theorem BodySupport.affine (h : BodySupport θ σ K) (hθ : Acute θ) (hn : 0 < n) :
    ∃ u : Caps n (Real.tan θ), AffineSupport θ σ u.val ∧ solid (Real.tan θ) u.val = K := by
  obtain ⟨Γ,ν,hΓ,he⟩ := h
  obtain ⟨u,hu,_,hg,hk,hν⟩ := hΓ.parametrization hθ hn
  have hm : MapsTo (position u) (disk n (Real.tan θ)) Γ := by
    rw [hg]; exact fun _ hx => mem_image_of_mem _ hx
  have hs : Supports (Real.tan θ) Γ (support u) := hg.symm ▸ hu.supports
  refine ⟨⟨u,hu⟩,⟨(hs.unique (support_pull hΓ hθ)).trans ?_,fun x hx => ?_⟩,hk.symm⟩
  · exact fun _ hx => (he ((zeta_bijective n hθ).mapsTo hx)).symm
  · rw [radiiMatrix_congr (of_acute hθ) he ((zeta_bijective n hθ).mapsTo hx)]
    exact changeChart_tensor hΓ hθ hu hm hν hx

theorem discriminant_change {M L T : Mat n} (hm : M.PosDef) (hl : L.PosDef) (ht : T.det ≠ 0)
    (he : M = Tᵀ * L * T) (hf : ∀ i, A i = Tᵀ * B i * T) :
    mixedDiscriminant (fun i => raised M (A i)) =
      mixedDiscriminant (fun i => raised L (B i)) := by
  rw [discriminant_raised hm,discriminant_raised hl,show A = fun i => Tᵀ * B i * T from funext hf,
    mixedDiscriminant_mul_left_right,he,det_mul,det_mul,det_transpose]
  have hp := hl.det_pos
  field_simp

theorem mixedTerm_zeta (hθ : Acute θ) (hx : x ∈ disk n (Real.tan θ))
    {V : Fin n → Caps n (Real.tan θ)} (hV : ∀ i, AffineSupport θ (U i) (V i).val) :
    mixedTerm θ U (zeta (Real.tan θ) x) = mixedRadii (fun i => support (V i).val) x :=
  (discriminant_change (A:=fun i => tauMat (support (V i).val) x)
    (B:=fun i => radiiMatrix θ (U i) (zeta (Real.tan θ) x))
    (gMat_pos x) (metricMatrix_pos θ _) (changeMatrix_det hθ x)
    (changeChart_metric hθ x) (fun i => (hV i).tensor x hx)).symm


end Wide

end CapillaryLp

