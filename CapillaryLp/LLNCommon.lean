import CapillaryLp.LLNFourthIso
import CapillaryLp.LLNClosed
import CapillaryLp.LLNSectionSix

/-! # The uniform shift for the smooth radial oblique field -/
noncomputable section

open Set Metric Filter Topology TauCeti
open scoped NNReal RealInnerProductSpace ContDiff

namespace CapillaryLp.DiskSpace

variable {ι : Type} {n : ℕ} {R : ℝ} {α : ℝ≥0} {x y : E n}
    {X Y Z : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {f f' : E n → X} {g : E n → Y} {D : E n → E n →L[ℝ] X} {m j : ℕ}
    {u v : E n → ℝ} {a b : E n}

open HolderModel
open scoped Matrix.Norms.Elementwise

namespace LLN

variable {B : HolderModel n R α m ℝ} {M : HolderModel n R α 4 ℝ}
    {N : HolderModel n R α 2 ℝ} {H : HolderModel n R α 3 ℝ}
    {G : HolderModel n R α 0 ℝ} {L : HolderModel n R α 1 ℝ}
    {d t : ℝ} {A : E n → DualMat n} {β : E n → E n}

/-- The assertion of LLN17, Theorem 2, for even functions with the regularity
of the coefficients in Section 6. The shift is independent of the index. -/
def UniformIso (n : ℕ) (R : ℝ) (α : ℝ≥0) (d : ℝ) : Prop :=
  ∀ (I : Type) (A : I → E n → DualMat n) (l b : ℝ), 0 < l → l ≤ b →
    UniformRegular R α 2 A → (∀ i x, x ∈ disk n R → A i (-x) = A i x) →
    (∀ i x, x ∈ disk n R → EllipticBounds l b (A i x)) →
    ∀ (M : HolderModel n R α 4 ℝ) (G : HolderModel n R α 0 ℝ) (L : HolderModel n R α 1 ℝ),
    ∃ t₀ > (0:ℝ), ∀ t ≥ t₀, ∀ i, ∀ Q : M.Even →L[ℝ] Output G L,
      IsP (A i) (fun x => d • x) t Q → Q.IsInvertible

end LLN
end CapillaryLp.DiskSpace
end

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

theorem commonShift_of_uniform
    (hu : 2 ≤ n → Acute θ → RangeCondition (radius θ) α →
      UniformIso n (radius θ) α (Real.sin θ)⁻¹) : CommonShift n θ α := by
  intro k M N O hθ U G L hk hkn C c δ hδ
  obtain ⟨f,hf,he,hc,l,b,hl,hb,hell⟩ := coefficient_exists O hθ hk hkn hδ C c
  have hr := stereoRange O hθ
  let S := closure (O.domain C c δ)
  let I := closure (f '' S)
  have ha : UniformRegular (radius θ) α 2 (fun i : I => coeff i.val) :=
    coefficients_closed hr (a:=f) (S:=S) ((A_regular O hθ C c δ).congr
      (fun i => (he i.val i.property).symm))
  obtain ⟨t,ht,hs⟩ := hu (by omega) hθ hr I _ l b hl hb ha
    (fun i x _ => coeff_even _ x) (fun i => hell _ i.property) U G L
  obtain ⟨V,hV,hv⟩ := family_P U G L (stereoRange O hθ) (Real.sin θ)⁻¹ t
  let e := stereoPull M U hθ O.range.low O.range.high.le
  let F (a : Coeff n (radius θ) α) := V a ∘L e.toContinuousLinearMap
  have hF : Continuous F := hV.clm_comp continuous_const
  have hi (a) (ha : a ∈ closure (f '' S)) : (F a).IsInvertible := by
    have hp := hs t le_rfl ⟨a,ha⟩ (V a) (hv a)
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
