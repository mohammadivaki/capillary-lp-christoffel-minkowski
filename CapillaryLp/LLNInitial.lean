import CapillaryLp.PowerEquation
import CapillaryLp.FourthIso

/-! # Lemma 6.1 for the initial equation of the degree homotopy -/
noncomputable section

open Set Metric Filter Topology TauCeti
open scoped NNReal RealInnerProductSpace ContDiff

namespace CapillaryLp.DiskSpace

variable {n k : ℕ} {R p : ℝ} {α : ℝ≥0} {u φ : E n → ℝ}

variable {M : HolderModel n R α 4 ℝ} {N : HolderModel n R α 2 ℝ}
    {J : HolderModel n R α 3 ℝ} {O : Operators M N k} {z₀ : M.Even}

/-- At q = 1 the derivative of the prescribed power vanishes.
The remaining pair is the isomorphism of Lemma 6.1 for m = 4. -/
theorem FamilySystem.initial_iso (F : FamilySystem O J p φ) (h : Background R k u)
    (hu : Solves R k 1 (psi k p φ 1) u)
    (he : EqOn (M.function z₀) (support u) (disk n R)) :
    (F.linearization 1 z₀).IsInvertible := by
  have hi := (h.hom_fourth O.range).full O.range (sigmaOperator_data O.range.pos h.smooth h.even k)
  obtain ⟨L,hL⟩ := hi.spherical M N J O.range
  have hl : F.linearization 1 z₀ = L.toContinuousLinearMap := by
    refine ContinuousLinearMap.ext fun z => ?_
    obtain ⟨v,hv,_,_,hv'⟩ := M.representative O.range (by decide) z
    obtain ⟨hi',hb⟩ := hL z v hv hv'
    refine Prod.ext (N.ext_even O.range.pos ?_) (J.boundary_ext fun x => ?_)
    · refine (F.interior_value h.high.le hu he hv hv').trans ?_
      intro x hx
      simpa only [shiftedSigma,sub_self,zero_mul,sub_zero] using! hi' hx
    exact (F.boundary_value 1 z₀ hv hv' x).trans (hb x)
  rw [hl]
  exact ContinuousLinearMap.isInvertible_iff_bijective.mpr L.bijective

end CapillaryLp.DiskSpace
