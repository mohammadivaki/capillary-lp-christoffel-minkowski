import CapillaryLp.LLNChartDerivative
import CapillaryLp.LLNPrincipalDerivative
import CapillaryLp.ClosedRelation

/-! # The change of coordinates on the even Hölder and trace spaces -/

noncomputable section

open Set Metric Filter Topology TauCeti
open scoped NNReal RealInnerProductSpace ContDiff

namespace CapillaryLp.DiskSpace.LLN

open Wide HolderModel

variable {n m : ℕ} {θ : ℝ} {α : ℝ≥0} {x z : E n}

variable (M : HolderModel n (Real.tan θ) α m ℝ)
    (N : HolderModel n (radius θ) α m ℝ)
    (hθ : Acute θ) (ha : 0 < α) (ha' : α ≤ 1)

private theorem chart_even {R r : ℝ} (A : HolderModel n R α m ℝ)
    (B : HolderModel n r α m ℝ) (hα : 0 < α) (hα' : α ≤ 1)
    {g : E n → E n} (hg : Smooth r g) (ho : ∀ x, g (-x) = -g x)
    (hm : MapsTo g (disk n r) (disk n R)) (u : A.Even) :
    ∃ v : B.Even, EqOn (B.function v) (A.function u ∘ g) (disk n r) := by
  have hf := UniformRegular.fixed (ι:=Unit) (A.function_reg u) hα
  refine B.of_even hα ((uniformRegular_pre hf hα hα' hg hm).regular ()) ?_
  intro x hx
  simp only [Function.comp_apply,ho,A.parity u _ (hm hx)]

include hθ ha ha' in
theorem stereoPull_exists :
    ∃ L : M.Even ≃L[ℝ] N.Even, ∀ u, EqOn (N.function (L u))
      (M.function u ∘ inverseChangeChart) (disk n (radius θ)) := by
  let P (z : disk n (radius θ)) := M.atPoint ⟨inverseChangeChart z,
    inverseChangeChart_region hθ z.property⟩
  have hp (u : M.Even) (z : disk n (radius θ)) :
      P z u = M.function u (inverseChangeChart z) := M.atPoint_apply _ _
  have ht (u : M.Even) (v : N.Even) : (∀ z, P z u = N.atPoint z v) ↔
      EqOn (N.function v) (M.function u ∘ inverseChangeChart) (disk n (radius θ)) := by
    simp only [hp,atPoint_apply]
    exact ⟨fun h z hz => (h ⟨z,hz⟩).symm,fun h z => (h z.2).symm⟩
  suffices hh : ∃ L : M.Even ≃L[ℝ] N.Even, ∀ u z, P z u = N.atPoint z (L u) by
    obtain ⟨L,hL⟩ := hh
    exact ⟨L,fun u => (ht _ _).mp (hL u)⟩
  apply relation_iso
  · intro u
    obtain ⟨v,hv⟩ := chart_even M N ha ha' (fun _ hz => inverseChangeChart_smooth hθ hz)
      inverseChangeChart_neg (inverseChangeChart_bijOn n hθ).mapsTo u
    refine ⟨v,(ht _ _).mpr hv,fun w hw => ?_⟩
    exact N.ext_even (radius_pos (of_acute hθ)) (((ht _ _).mp hw).trans hv.symm)
  · intro v
    obtain ⟨u,hu⟩ := chart_even N M ha ha' (fun x _ => changeChart_smooth x)
      changeChart_neg (changeChart_bijOn n hθ).mapsTo v
    refine ⟨u,(ht _ _).mpr ?_,fun w hw => M.ext_even hθ.tan_pos ?_⟩
    · intro z hz
      rw [Function.comp_apply,hu (inverseChangeChart_region hθ hz),Function.comp_apply,
        changeChart_inverseChangeChart hθ hz]
    · intro x hx
      have hh := (ht w v).mp hw (changeChart_region hθ hx)
      rw [Function.comp_apply,inverseChangeChart_changeChart] at hh
      exact hh.symm.trans (hu hx).symm

/-- Precomposition with the inverse stereographic coordinate change. -/
def stereoPull : M.Even ≃L[ℝ] N.Even :=
  (stereoPull_exists M N hθ ha ha').choose

theorem stereoPull_eq (u : M.Even) :
    EqOn (N.function (stereoPull M N hθ ha ha' u))
      (M.function u ∘ inverseChangeChart) (disk n (radius θ)) :=
  (stereoPull_exists M N hθ ha ha').choose_spec u

theorem stereoPull_apply (u : M.Even) (hz : z ∈ disk n (radius θ)) :
    N.function (stereoPull M N hθ ha ha' u) z = M.function u (inverseChangeChart z) :=
  stereoPull_eq M N hθ ha ha' u hz

theorem stereoPull_changeChart (u : M.Even) (hx : x ∈ disk n (Real.tan θ)) :
    N.function (stereoPull M N hθ ha ha' u) (changeChart x) = M.function u x := by
  rw [stereoPull_apply M N hθ ha ha' u (changeChart_region hθ hx),inverseChangeChart_changeChart]

theorem stereoPull_symm (v : N.Even) :
    EqOn (M.function ((stereoPull M N hθ ha ha').symm v))
      (N.function v ∘ changeChart) (disk n (Real.tan θ)) := by
  intro x hx
  rw [Function.comp_apply,← stereoPull_changeChart M N hθ ha ha' _ hx,
    ContinuousLinearEquiv.apply_symm_apply]

theorem stereoPull_rep (u : M.Even) :
    ∃ s : E n → ℝ, ContDiff ℝ m s ∧ Regular (radius θ) α m s ∧ EvenOn (radius θ) s ∧
      EqOn (N.function (stereoPull M N hθ ha ha' u)) s (disk n (radius θ)) ∧
      EqOn (M.function u) (s ∘ changeChart) (disk n (Real.tan θ)) := by
  let v := stereoPull M N hθ ha ha' u
  obtain ⟨s,hc,he,hr⟩ := (N.function_reg v).extension (radius_pos (of_acute hθ)) ha
  refine ⟨s,hc,hr,?_,he.symm,?_⟩
  · intro z hz
    rw [he (show -z ∈ disk n (radius θ) by simpa using hz),he hz,N.parity v z hz]
  · intro x hx
    exact (stereoPull_changeChart M N hθ ha ha' u hx).symm.trans
      (he (changeChart_region hθ hx)).symm

def toStereoRim (x : Rim n (Real.tan θ)) : Rim n (radius θ) :=
  ⟨changeChart x,changeChart_rim hθ x.property⟩

def toAffineRim (z : Rim n (radius θ)) : Rim n (Real.tan θ) :=
  ⟨inverseChangeChart z,inverseChangeChart_rim hθ z.property⟩

@[simp] theorem toAffineRim_toStereoRim (x : Rim n (Real.tan θ)) :
    toAffineRim hθ (toStereoRim hθ x) = x := by
  apply Subtype.ext
  exact inverseChangeChart_changeChart (x : E n)

@[simp] theorem toStereoRim_toAffineRim (z : Rim n (radius θ)) :
    toStereoRim hθ (toAffineRim hθ z) = z := by
  apply Subtype.ext
  exact changeChart_inverseChangeChart hθ (mem_disk.mpr z.property.le)

include ha ha' in
theorem stereoTrace_exists :
    ∃ B : M.Boundary ≃L[ℝ] N.Boundary, ∀ u z,
      M.boundaryAt (toAffineRim hθ z) u = N.boundaryAt z (B u) := by
  let L := stereoPull M N hθ ha ha'
  have he (u : M.Even) (z : Rim n (radius θ)) :
      M.boundaryAt (toAffineRim hθ z) (M.trace u) = N.boundaryAt z (N.trace (L u)) := by
    rw [boundaryAt_trace,boundaryAt_trace,atRim_apply,atRim_apply]
    exact (stereoPull_apply M N hθ ha ha' u (mem_disk.mpr z.property.le)).symm
  apply relation_iso (fun z => M.boundaryAt (toAffineRim hθ z)) N.boundaryAt
  · intro f
    obtain ⟨u,rfl⟩ := M.trace_onto f
    exact ⟨_,he u,fun g hg => N.boundary_ext fun z => (hg z).symm.trans (he u z)⟩
  · intro g
    obtain ⟨v,rfl⟩ := N.trace_onto g
    obtain ⟨u,rfl⟩ := L.surjective v
    refine ⟨_,he u,fun f hf => M.boundary_ext fun x => ?_⟩
    have hh := (hf (toStereoRim hθ x)).trans (he u (toStereoRim hθ x)).symm
    simpa only [toAffineRim_toStereoRim] using hh

/-- The induced equivalence of the quotient spaces of boundary traces. -/
def stereoTrace : M.Boundary ≃L[ℝ] N.Boundary :=
  (stereoTrace_exists M N hθ ha ha').choose

theorem stereoTrace_apply (u : M.Boundary) (z : Rim n (radius θ)) :
    N.boundaryAt z (stereoTrace M N hθ ha ha' u) = M.boundaryAt (toAffineRim hθ z) u :=
  ((stereoTrace_exists M N hθ ha ha').choose_spec u z).symm

theorem stereoTrace_changeChart (u : M.Boundary) (x : Rim n (Real.tan θ)) :
    N.boundaryAt (toStereoRim hθ x) (stereoTrace M N hθ ha ha' u) = M.boundaryAt x u := by
  rw [stereoTrace_apply,toAffineRim_toStereoRim]

theorem stereoTrace_symm (v : N.Boundary) (x : Rim n (Real.tan θ)) :
    M.boundaryAt x ((stereoTrace M N hθ ha ha').symm v) = N.boundaryAt (toStereoRim hθ x) v := by
  rw [← stereoTrace_changeChart M N hθ ha ha' _ x,ContinuousLinearEquiv.apply_symm_apply]

theorem stereoTrace_trace (u : M.Even) :
    stereoTrace M N hθ ha ha' (M.trace u) = N.trace (stereoPull M N hθ ha ha' u) := by
  apply N.boundary_ext
  intro z
  rw [stereoTrace_apply,boundaryAt_trace,boundaryAt_trace,atRim_apply,atRim_apply]
  exact (stereoPull_apply M N hθ ha ha' u (mem_disk.mpr z.property.le)).symm

theorem stereoTrace_rep (f : M.Boundary) :
    ∃ s : E n → ℝ, ContDiff ℝ m s ∧ Regular (radius θ) α m s ∧ EvenOn (radius θ) s ∧
      (∀ z : Rim n (radius θ), N.boundaryAt z (stereoTrace M N hθ ha ha' f) = s z) ∧
      (∀ x : Rim n (Real.tan θ), M.boundaryAt x f = s (changeChart x)) := by
  obtain ⟨u,rfl⟩ := M.trace_onto f
  obtain ⟨s,hc,hr,he,hv,hu⟩ := stereoPull_rep M N hθ ha ha' u
  refine ⟨s,hc,hr,he,fun z => ?_,fun x => ?_⟩
  · rw [stereoTrace_trace,boundaryAt_trace,atRim_apply]
    exact hv (mem_disk.mpr z.property.le)
  · rw [boundaryAt_trace,atRim_apply]
    exact hu (mem_disk.mpr x.property.le)

theorem stereoPull_gradient (hm : 1 ≤ m) (u : M.Even) (hz : z ∈ disk n (radius θ)) :
    N.gradient (stereoPull M N hθ ha ha' u) z =
      M.gradient u (inverseChangeChart z) ∘L fderiv ℝ inverseChangeChart z := by
  have hd := ((inverseChangeChart_smooth hθ hz).differentiableAt
    (by simp)).hasFDerivAt.hasFDerivWithinAt (s:=disk n (radius θ))
  have hf := (M.has hm u.val _ (inverseChangeChart_region hθ hz)).comp z hd
    (inverseChangeChart_bijOn n hθ).mapsTo
  have he := stereoPull_eq M N hθ ha ha' u
  exact (disk_unique n (radius_pos (of_acute hθ)) _ hz).eq
    (N.has hm _ _ hz) (hf.congr he (he hz))

theorem stereoPull_mu (hm : 1 ≤ m) (u : M.Even) (hz : ‖z‖ = radius θ) :
    N.gradient (stereoPull M N hθ ha ha' u) z (stereoOblique θ z) =
      M.gradient u (inverseChangeChart z) (mu (Real.tan θ) (inverseChangeChart z)) := by
  rw [stereoPull_gradient M N hθ ha ha' hm u (mem_disk.mpr hz.le),
    ContinuousLinearMap.comp_apply,inverseChangeChart_mu hθ hz]

section Boundary

variable {k : ℕ} {p : ℝ} {φ : E n → ℝ}
    {X : HolderModel n (Real.tan θ) α 4 ℝ} {Y : HolderModel n (Real.tan θ) α 2 ℝ}
    {J : HolderModel n (Real.tan θ) α 3 ℝ} {O : Operators X Y k}
    (Z : HolderModel n (radius θ) α 4 ℝ) (D : HolderModel n (radius θ) α 3 ℝ)

/-- The boundary operator of the homotopy in stereographic coordinates. -/
theorem stereoTrace_robin (H : FamilySystem O J p φ) (u : X.Even) (z : Rim n (radius θ)) :
    D.boundaryAt z (stereoTrace J D hθ ha ha' (H.boundary u)) =
      Z.gradient (stereoPull X Z hθ ha ha' u) z (stereoOblique θ z) -
        Real.cot θ * Z.function (stereoPull X Z hθ ha ha' u) z := by
  rw [stereoTrace_apply,H.robin,stereoPull_mu X Z hθ ha ha' (by decide) u z.property,
    stereoPull_apply X Z hθ ha ha' u (mem_disk.mpr z.property.le),
    show (Real.tan θ)⁻¹ = Real.cot θ by rw [Real.cot_eq_cos_div_sin,Real.tan_eq_sin_div_cos,inv_div]]
  rfl

end Boundary

end CapillaryLp.DiskSpace.LLN
