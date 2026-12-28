import CapillaryLp.LLNPrincipalDerivative
import CapillaryLp.LLNChart

/-! # The stereographic coefficient of the interior equation -/
noncomputable section

open Set Metric Filter Topology TauCeti Matrix
open scoped NNReal RealInnerProductSpace ContDiff Matrix.Norms.Elementwise

namespace CapillaryLp.DiskSpace.LLN

open Wide

variable {n k : ℕ} {θ δ : ℝ} {α : ℝ≥0} {x z : E n}
    {M : HolderModel n (Real.tan θ) α 4 ℝ} {N : HolderModel n (Real.tan θ) α 2 ℝ}

/-- The derivative of the interior equation with respect to the Hessian
of the stereographic support, with the value and first derivatives fixed. -/
def A (O : Operators M N k) (s : M.Even) (z : E n) : DualMat n :=
  affineA O s (inverseChangeChart z)

theorem A_apply (O : Operators M N k) (s : M.Even) (x : E n) (H : Mat n) :
    A O s (changeChart x) H =
      jetSymbol k x (matrixField M (O.W s) x) ((changeMatrix x)ᵀ * H * changeMatrix x) := by
  rw [A,inverseChangeChart_changeChart]
  rfl

set_option maxHeartbeats 600000 in
theorem A_continuous (O : Operators M N k) (hθ : Acute θ) :
    Continuous (fun p : M.Even × disk n (radius θ) => A O p.1 p.2) := by
  let f (z : disk n (radius θ)) : disk n (Real.tan θ) :=
    ⟨inverseChangeChart z, inverseChangeChart_region hθ z.property⟩
  have hc : ContinuousOn inverseChangeChart (disk n (radius θ)) :=
    fun z hz => (inverseChangeChart_smooth hθ hz).continuousAt.continuousWithinAt
  have hf : Continuous f :=
    (continuousOn_iff_continuous_domRestrict.mp hc).subtype_mk
      (fun z => inverseChangeChart_region hθ z.property)
  exact (affineA_continuous O).comp (f:=fun p : M.Even × disk n (radius θ) => (p.1, f p.2))
    (continuous_fst.prodMk (hf.comp continuous_snd))

/-- Continuous dependence on the support in the supremum norm. -/
def coefficientMap (O : Operators M N k) (hθ : Acute θ) :
    C(M.Even, C(↥(disk n (radius θ)), DualMat n)) :=
  (⟨_,A_continuous O hθ⟩ : C(M.Even × disk n (radius θ), DualMat n)).curry

@[simp] theorem coefficientMap_apply (O : Operators M N k) (hθ : Acute θ)
    (s : M.Even) (z : disk n (radius θ)) : coefficientMap O hθ s z = A O s z := rfl

theorem changeChart_derivative_neg (x : E n) :
    fderiv ℝ changeChart (-x) = fderiv ℝ changeChart x := by
  let T := -(ContinuousLinearMap.id ℝ (E n))
  have he : changeChart ∘ T = -changeChart := funext changeChart_neg
  have hd := ((changeChart_smooth (T x)).differentiableAt (by simp)).hasFDerivAt.comp x T.hasFDerivAt
  rw [he] at hd
  have h := hd.fderiv
  rw [fderiv_neg] at h
  apply ContinuousLinearMap.ext
  intro a
  have hh : -(fderiv ℝ changeChart x a) = fderiv ℝ changeChart (-x) (-a) :=
    DFunLike.congr_fun h a
  rw [map_neg] at hh
  exact neg_injective hh.symm

theorem A_even (O : Operators M N k) (hθ : Acute θ) (s : M.Even)
    (hz : z ∈ disk n (radius θ)) : A O s (-z) = A O s z := by
  obtain ⟨u,hu,_,hp,he⟩ := M.representative O.range (by decide) (O.W s)
  have hx := inverseChangeChart_region hθ hz
  have hn : -inverseChangeChart z ∈ disk n (Real.tan θ) := by simpa using hx
  have hv := matrixField_eq M O.range.pos he hu
  have hw := hess_even O.range.pos (w_reg n _) (fun _ _ => w_neg _) hx
  simp only [A,affineA,inverseChangeChart_neg,hv hn,hv hx,hess_even O.range.pos hu hp hx,
    chartSymbol,changeChart_derivative_neg,jetSymbol,sigmaFactor,w_neg,hw]

theorem A_elliptic (O : Operators M N k) (hθ : Acute θ) (hk : 1 ≤ k)
    (hkn : k < n) (hδ : 0 < δ) (C c : ℝ) :
    ∃ l L, 0 < l ∧ l ≤ L ∧ ∀ s ∈ closure (O.domain C c δ),
      ∀ z ∈ disk n (radius θ), EllipticBounds l L (A O s z) := by
  obtain ⟨l,L,hl,hL,hb⟩ := affineA_elliptic O hθ hk hkn hδ C c
  exact ⟨l,L,hl,hL,fun s hs z hz => hb s hs _ (inverseChangeChart_region hθ hz)⟩

theorem A_regular (O : Operators M N k) (hθ : Acute θ) (C c δ : ℝ) :
    UniformRegular (radius θ) α 2 (fun s : closure (O.domain C c δ) => A O s.val) := by
  have hg : Smooth (radius θ) (inverseChangeChart (n:=n)) :=
    fun _ hz => inverseChangeChart_smooth hθ hz
  exact @uniformRegular_pre n (Real.tan θ) α _ (DualMat n) _ _ 2 (radius θ)
    _ inverseChangeChart (inferInstanceAs (FiniteDimensional ℝ (DualMat n)))
    (affineA_regular O C c δ) O.range.low O.range.high.le hg
    (fun _ hz => inverseChangeChart_region hθ hz)

theorem interior_value (O : Operators M N k) (hθ : Acute θ) {s : M.Even} {u : E n → ℝ}
    (hu : C2 (radius θ) u)
    (he : EqOn (M.function s) (u ∘ changeChart) (disk n (Real.tan θ)))
    (hz : z ∈ disk n (radius θ)) :
    N.function (O.S s) (inverseChangeChart z) = jetValue k (inverseChangeChart z)
      (chartHessian (inverseChangeChart z) (u z) (fderiv ℝ u z) (Hess u z)) := by
  have hv : C2 (Real.tan θ) (u ∘ changeChart) := fun y hy =>
    (hu _ (changeChart_region hθ hy)).comp _ ((changeChart_smooth y).of_le (by simp))
  obtain ⟨x,hx,rfl⟩ := (changeChart_bijOn n hθ).surjOn hz
  rw [inverseChangeChart_changeChart, O.symmetric s _ hv he hx,
    ← hessian_lift_chart (hu _ hz),jetValue_hess]

theorem A_derivative (O : Operators M N k) (hθ : Acute θ) {s : M.Even} {u : E n → ℝ}
    (hu : C2 (radius θ) u)
    (he : EqOn (M.function s) (u ∘ changeChart) (disk n (Real.tan θ)))
    (hz : z ∈ disk n (radius θ)) (t : ℝ) :
    HasFDerivAt (fun D => jetValue k (inverseChangeChart z)
        (chartHessian (inverseChangeChart z) (u z) (fderiv ℝ u z) D) - t)
      (A O s z) (Hess u z) := by
  have hv : C2 (Real.tan θ) (u ∘ changeChart) := fun y hy =>
    (hu _ (changeChart_region hθ hy)).comp _ ((changeChart_smooth y).of_le (by simp))
  obtain ⟨x,hx,rfl⟩ := (changeChart_bijOn n hθ).surjOn hz
  rw [A,inverseChangeChart_changeChart]
  exact affineA_derivative O hv he hx (hu _ hz) t

end CapillaryLp.DiskSpace.LLN
