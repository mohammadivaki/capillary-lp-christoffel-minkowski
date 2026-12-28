import CapillaryLp.WideLayer

/-! # The surface coefficients of the local Steiner polynomial -/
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

def coefficient (θ : ℝ) (Γ : Set (E (n+1))) (ν : E (n+1) → E (n+1))
    (Y : E n → E (n+1)) (j : ℕ) (x : E n) :=
  (fderiv ℝ Y x).normDet * surfaceWeight θ Γ ν j (Y x)

theorem coefficient_cont (g : NormalPatch R Γ ν Y Z) (θ : ℝ) (hj : j ≤ n) :
    ContinuousOn (coefficient θ Γ ν Y j) (disk n R) := by
  refine (patch_density_cont g).continuousOn.mul ?_
  refine ContinuousOn.mul ?_ (g.esymm_cont hj)
  have hc : Continuous (fun x => 1 - Real.cos θ * ⟪Z x,vertical n⟫) :=
    continuous_const.sub (continuous_const.mul (g.smoothZ.continuous.inner continuous_const))
  exact hc.continuousOn.congr fun x hx => by
    change 1 - Real.cos θ * ⟪ν (Y x),vertical n⟫ = _
    rw [g.normal _ hx]

theorem coefficient_integral (g : NormalPatch R Γ ν Y Z) (θ : ℝ) (hW : MeasurableSet W) (j : ℕ) :
    (∫ x in patchDomain R θ Z W, coefficient θ Γ ν Y j x) =
      ∫ q in Γ ∩ translatedNormal θ ν ⁻¹' W, surfaceWeight θ Γ ν j q ∂μHE[n] := by
  rw [normal_patch_image g θ]
  have he := TauCeti.integral_image_eq_integral_normDet_fderiv_smul (patch_measurable g θ hW)
    (fun x _ => g.diffY x) (fun _ hx => g.immersion hx.2)
    (g.surface.injOn.mono patch_subset) (surfaceWeight θ Γ ν j)
  rw [finrank_euclideanSpace_fin] at he
  exact he.symm

theorem coefficient_integrable (g : NormalPatch R Γ ν Y Z) (θ : ℝ) (W : Set (E (n+1)))
    (hj : j ≤ n) (r : ℝ) :
    IntegrableOn (fun p : Space n => coefficient θ Γ ν Y j p.1 * p.2^j)
      (patchDomain R θ Z W ×ˢ Ioo 0 r) (volume.prod volume) := by
  have hm : MapsTo (Prod.fst : Space n → E n) (disk n R ×ˢ Icc 0 r) (disk n R) :=
    fun _ h => h.1
  have hc := ((coefficient_cont g θ hj).comp continuousOn_fst hm).mul
    (continuousOn_snd.pow j)
  exact (hc.integrableOn_compact ((disk_compact n R).prod isCompact_Icc)).mono_set
    (Set.prod_mono patch_subset Ioo_subset_Icc_self)

theorem sweep_expansion (g : NormalPatch R Γ ν Y Z) (hθ : Angle θ)
    (hx : u₀.1 ∈ disk n R) (ht : 0 ≤ u₀.2) :
    |(fderiv ℝ (sweepMap θ Y Z) u₀).det| =
      ∑ j ∈ Finset.range (n+1), coefficient θ Γ ν Y j u₀.1 * u₀.2^j := by
  rw [sweep_jacobian g hθ hx ht,Finset.mul_sum,Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [coefficient,surfaceWeight,g.normal _ hx,factor]
  ring

theorem integrate_layer (g : NormalPatch R Γ ν Y Z) (hθ : Angle θ)
    (hW : MeasurableSet W) (hr : 0 < r) :
    (∫ p in patchDomain R θ Z W ×ˢ Ioo (0:ℝ) r, |(fderiv ℝ (sweepMap θ Y Z) p).det|
      ∂volume.prod volume) =
      ∑ j ∈ Finset.range (n+1), r^(j+1) / (j+1:ℝ) *
        ∫ q in Γ ∩ translatedNormal θ ν ⁻¹' W, surfaceWeight θ Γ ν j q ∂μHE[n] := by
  let F (j : ℕ) (p : Space n) := coefficient θ Γ ν Y j p.1 * p.2 ^ j
  have hm := (patch_measurable g θ hW).prod (measurableSet_Ioo (a:=(0:ℝ)) (b:=r))
  have hi (j : ℕ) (hj : j ∈ Finset.range (n+1)) :
      IntegrableOn (F j) (patchDomain R θ Z W ×ˢ Ioo 0 r) (volume.prod volume) :=
    coefficient_integrable g θ W (Nat.le_of_lt_succ (Finset.mem_range.mp hj)) _
  refine Eq.trans (setIntegral_congr_fun hm (fun p hp => sweep_expansion g hθ hp.1.2
    (le_of_lt hp.2.1))) ?_
  rw [integral_finsetSum (f:=F) _ hi]
  refine Finset.sum_congr rfl fun j _ => ?_
  unfold F
  rw [setIntegral_prod_mul (coefficient θ Γ ν Y j) (fun t : ℝ => t^j),coefficient_integral g θ hW,setIntegral_congr_set Ioo_ae_eq_Ioc,
    integral_Ioc_pow hr.le,mul_comm]


end Wide

end CapillaryLp

