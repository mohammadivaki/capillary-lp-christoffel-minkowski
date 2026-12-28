import CapillaryLp.LLNEven
import CapillaryLp.LLNDependence
import CapillaryLp.LLNPull
import CapillaryLp.LLNDegree

/-! # A common shift on the whole closure of the domain in Section 6 -/
noncomputable section

open Set Metric Filter Topology TauCeti
open scoped NNReal RealInnerProductSpace ContDiff Matrix.Norms.Elementwise

namespace CapillaryLp.DiskSpace.LLN

open Wide HolderModel
open CapillaryLp.LLN

variable {ι : Type} {n k : ℕ} {θ δ c C p q r t : ℝ} {α : ℝ≥0}
    {M : HolderModel n (Real.tan θ) α 4 ℝ} {N : HolderModel n (Real.tan θ) α 2 ℝ}
    {H : HolderModel n (Real.tan θ) α 3 ℝ} {O : Operators M N k}
    {U : HolderModel n (radius θ) α 4 ℝ} {V : HolderModel n (radius θ) α 2 ℝ}
    {W : HolderModel n (radius θ) α 3 ℝ} {G : HolderModel n (radius θ) α 0 ℝ}
    {L : HolderModel n (radius θ) α 1 ℝ}
    {D : Input V W →L[ℝ] Output G L} {Q : M.Even → U.Even →L[ℝ] Output G L}
    {φ u v : E n → ℝ} {F : FamilySystem O H p φ}

def chartJ (O : Operators M N k) (H : HolderModel n (Real.tan θ) α 3 ℝ)
    (hθ : Acute θ) (D : Input V W →L[ℝ] Output G L) :
    Input N H →L[ℝ] Output G L :=
  D ∘L ((stereoPull N V hθ O.range.low O.range.high.le).prodCongr
    (stereoTrace H W hθ O.range.low O.range.high.le)).toContinuousLinearMap

def chartP (O : Operators M N k) (hθ : Acute θ)
    (Q : M.Even → U.Even →L[ℝ] Output G L) (s : M.Even) :
    M.Even →L[ℝ] Output G L :=
  Q s ∘L (stereoPull M U hθ O.range.low O.range.high.le).toContinuousLinearMap

theorem chartJ_iso (O : Operators M N k) (H : HolderModel n (Real.tan θ) α 3 ℝ)
    (hθ : Acute θ) (hD : D.IsInvertible) : (chartJ O H hθ D).IsInvertible := by
  obtain ⟨e,he⟩ := hD
  rw [← he]
  exact ⟨((stereoPull N V hθ O.range.low O.range.high.le).prodCongr
    (stereoTrace H W hθ O.range.low O.range.high.le)).trans e,rfl⟩

theorem stereoRange (O : Operators M N k) (hθ : Acute θ) : RangeCondition (radius θ) α :=
  ⟨radius_pos (of_acute hθ),O.range.low,O.range.high⟩

structure FrozenFamily (O : Operators M N k) (hθ : Acute θ) (C c δ t : ℝ)
    (Q : M.Even → U.Even →L[ℝ] Output G L) : Prop where
  pos : 0 < t
  formula : ∀ s ∈ closure (O.domain C c δ), IsP (A O s) (stereoOblique θ) t (Q s)
  cont : ContinuousOn (chartP O hθ Q) (closure (O.domain C c δ))
  iso : ∀ s ∈ closure (O.domain C c δ), (chartP O hθ Q s).IsInvertible
  inverses : IsCompact (closure ((fun s => (chartP O hθ Q s).inverse) '' closure (O.domain C c δ)))

theorem IsP.congr {B B' : E n → DualMat n} {T : U.Even →L[ℝ] Output G L}
    (h : IsP B (stereoOblique θ) t T) (he : EqOn B B' (disk n (radius θ))) :
    IsP B' (stereoOblique θ) t T := by
  constructor
  · intro s u hu hs x hx
    rw [h.first s u hu hs hx,P₁,P₁,he hx]
  intro s u hu hs x
  rw [h.boundary s u hu hs x]
  simp only [P,P₂,he (mem_disk.mpr x.2.le)]

theorem shifted_family (O : Operators M N k) (hθ : Acute θ)
    (U : HolderModel n (radius θ) α 4 ℝ) (G : HolderModel n (radius θ) α 0 ℝ)
    (L : HolderModel n (radius θ) α 1 ℝ) (hk : 1 ≤ k) (hkn : k < n)
    (hδ : 0 < δ) (C c : ℝ) (hshift : ShiftTheorem n (radius θ) α) :
    ∃ (t : ℝ) (Q : M.Even → U.Even →L[ℝ] Output G L), FrozenFamily O hθ C c δ t Q := by
  obtain ⟨f,hf,he,hc,l,b,hl,hb,hell⟩ := coefficient_exists O hθ hk hkn hδ C c
  obtain ⟨B,hB⟩ := hc.isBounded.exists_norm_le
  have hb' : 0 < 1 / (1 + Real.cos θ) := by have := hθ.cos_pos; positivity
  obtain ⟨t,ht,hs⟩ := hshift (Real.sin θ)⁻¹
    (fun _ _ => (stereoOblique_smooth n θ).contDiffAt) _ hb'
    (fun _ hx => (stereoOblique_inner (of_acute hθ) hx).ge) l b B hl hb
  obtain ⟨V,hV,hv⟩ := family_P U G L (stereoRange O hθ) (Real.sin θ)⁻¹ t
  let e := stereoPull M U hθ O.range.low O.range.high.le
  let F (a : Coeff n (radius θ) α) := V a ∘L e.toContinuousLinearMap
  have hF : Continuous F := hV.clm_comp continuous_const
  let S := closure (O.domain C c δ)
  have hi (a) (ha : a ∈ closure (f '' S)) : (F a).IsInvertible := by
    have hp := P_iso (stereoRange O hθ) (fun z _ => coeff_even a z)
      (fun z _ => stereoOblique_neg θ z) (hs t le_rfl a (hB a ha) (hell a ha)) (hv a)
    obtain ⟨A,hA⟩ := hp
    exact ⟨e.trans A,by unfold F; rw [← hA]; rfl⟩
  refine ⟨t,V ∘ f,ht,fun s h => IsP.congr (hv _) (he s h),hF.comp_continuousOn hf,
    fun s h => hi _ (subset_closure ⟨s,h,rfl⟩),?_⟩
  have hd : ContinuousOn (fun a => (F a).inverse) (closure (f '' S)) := fun a ha =>
    (((hi a ha).contDiffAt_map_inverse (n:=0)).continuousAt.comp hF.continuousAt).continuousWithinAt
  have hk' := hc.image_of_continuousOn hd
  refine hk'.of_isClosed_subset isClosed_closure (closure_minimal ?_ hk'.isClosed)
  rintro _ ⟨s,h,rfl⟩
  exact ⟨f s,subset_closure ⟨s,h,rfl⟩,rfl⟩

end CapillaryLp.DiskSpace.LLN
