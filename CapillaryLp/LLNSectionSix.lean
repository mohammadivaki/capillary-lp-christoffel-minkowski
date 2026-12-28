import CapillaryLp.LLNCompact
import CapillaryLp.LLNComputation
import CapillaryLp.LLNRobin
import CapillaryLp.LLNSphere
import CapillaryLp.CapMain

/-! # The initial index and the homotopy of Hu and Ivaki, Section 6 -/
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

theorem auxiliary_iso (O : Operators M N k) (hθ : Acute θ) (hn : 2 ≤ n)
    (hD : IsJ D) : D.IsInvertible :=
  J_iso (stereoRange O hθ) (by omega)
    (fun _ _ => S_solve hn (stereoRange O hθ))
    (fun _ => T_solve hn (stereoRange O hθ)) hD

theorem homotopy (F : FamilySystem O H p φ) {hθ : Acute θ}
    (hD : IsJ D) (hQ : FrozenFamily O hθ r c δ t Q)
    (h : Operators.Margin M k p φ C c δ) (hr : C < r)
    (hk : 1 ≤ k) (hkn : k < n) (hφ : Admissible θ k p φ) :
    Homotopy F.equation (chartJ O H hθ D) (chartP O hθ Q) (O.domain r c δ) p := by
  refine ⟨O.domain_open,?_,hQ.cont,chartJ_iso O H hθ (auxiliary_iso O hθ (by omega) hD),
    hQ.iso,K_compact F hD hQ h.lower hφ,?_⟩
  · rintro ⟨q,z⟩ hz
    exact (F.closed_smooth h.lower hz.2 q).continuousAt.continuousWithinAt
  exact fun _ hq _ hy hf => h.interior hr hkn.le hq hy ((F.closed_zero h.lower hy).mp hf)

def DegreeResult (F : FamilySystem O H p φ) (hθ : Acute θ)
    (D : Input V W →L[ℝ] Output G L) (Q : M.Even → U.Even →L[ℝ] Output G L)
    (r c δ : ℝ) : Prop :=
  ∃ z₀, Computation F.equation (chartJ O H hθ D) (chartP O hθ Q) (O.domain r c δ) p
    z₀ (F.linearization 1 z₀)

theorem degree_of_initial (F : FamilySystem O H p φ)
    (h : Operators.Margin M k p φ C c δ) (hr : C < r)
    (hk : 1 ≤ k) (hkn : k < n) (hp : 1 < p) (hpk : p < k+1)
    (hθ : Acute θ) (hφ : Admissible θ k p φ)
    (hv : ContDiff ℝ ∞ v) (he : EvenOn (Real.tan θ) v)
    (hs : Solves (Real.tan θ) k 1 (psi k p φ 1) v)
    (hD : IsJ D) (hQ : FrozenFamily O hθ r c δ t Q) :
    DegreeResult F hθ D Q r c δ := by
  have hd : Smooth (Real.tan θ) v := fun _ _ => hv.contDiffAt
  have hw := Operators.solution_weak hθ hkn.le hs hd he
  obtain ⟨z₀,heq⟩ := M.of_even O.range.low
    (regular_smooth O.range.high.le (smooth_support hd) 4) hw.parity
  have hz : z₀ ∈ O.domain r c δ := h.mem hr (left_mem_Icc.mpr hp.le) hw heq
  have hz' : F.equation (1,z₀) = 0 := (F.closed_zero h.lower (subset_closure hz)).mpr
    ((Operators.zero_iff hkn.le hw.regular.c3.c2 heq).mpr hw.prescribed)
  have hun : ∀ z ∈ O.domain r c δ, F.equation (1,z) = 0 → z = z₀ := by
    intro z hzm hzf
    obtain ⟨w,hw',hw₁⟩ := Operators.closed_weak h.lower hkn.le (subset_closure hzm)
      ((F.closed_zero h.lower (subset_closure hzm)).mp hzf)
    have hsol := hw₁.solves hθ hk hkn le_rfl (hφ.power hk hp.le le_rfl)
    have hv' := hsol.unique_even hs hθ.tan_pos hk hkn le_rfl (hp.trans hpk) hw₁.lift_even he
    refine M.ext_even hθ.tan_pos (hw'.trans (EqOn.trans ?_ heq.symm))
    intro x hx
    exact (congrFun (support_lift w) x).symm.trans (congrArg (· / CapillaryLp.w x) (hv' hx))
  have hb : Background (Real.tan θ) k v := ⟨hk,hkn,hd,hs.cap,hs.pos,he⟩
  have hi := F.bijective hb hs le_rfl (hp.trans hpk) heq
  exact ⟨z₀,compute (homotopy F hD hQ h hr hk hkn hφ) hp.le hz hz' hun
    (F.has_deriv 1 (FamilySystem.closed_pos h.lower (subset_closure hz)))
    (ContinuousLinearMap.isInvertible_iff_bijective.mpr hi)⟩

/-- The uniform fourth-order isomorphism for the coefficient family of Section 6. -/
def CommonShift (n : ℕ) (θ : ℝ) (α : ℝ≥0) : Prop :=
  ∀ {k : ℕ} {M : HolderModel n (Real.tan θ) α 4 ℝ} {N : HolderModel n (Real.tan θ) α 2 ℝ}
    (O : Operators M N k) (hθ : Acute θ)
    (U : HolderModel n (radius θ) α 4 ℝ) (G : HolderModel n (radius θ) α 0 ℝ)
    (L : HolderModel n (radius θ) α 1 ℝ), 1 ≤ k → k < n →
    ∀ C c δ : ℝ, 0 < δ → ∃ (t : ℝ) (Q : M.Even → U.Even →L[ℝ] Output G L),
      FrozenFamily O hθ C c δ t Q

theorem commonShift_of_classical (hs : ShiftTheorem n (radius θ) α) : CommonShift n θ α := by
    intro k M N O hθ U G L hk hkn C c δ hδ
    exact shifted_family O hθ U G L hk hkn hδ C c hs

def SectionSix (F : FamilySystem O H p φ) (hθ : Acute θ) (r c δ : ℝ) : Prop :=
  let U := diskModel n (radius θ) α 4
  let V := diskModel n (radius θ) α 2
  let W := diskModel n (radius θ) α 3
  let G := diskModel n (radius θ) α 0
  let L := diskModel n (radius θ) α 1
  ∃ (t : ℝ) (D : Input V W →L[ℝ] Output G L) (Q : M.Even → U.Even →L[ℝ] Output G L),
    IsJ D ∧ FrozenFamily O hθ r c δ t Q ∧ DegreeResult F hθ D Q r c δ

theorem continuation (hshift : CommonShift n θ α) (hk : 1 ≤ k) (hkn : k < n) (hp : 1 < p) (hpk : p < k+1)
    (hθ : Acute θ) (hφ : Admissible θ k p φ) (ha : 0 < α) (ha' : α < 1)
    (hv : ContDiff ℝ ∞ v) (he : EvenOn (Real.tan θ) v)
    (hs : Solves (Real.tan θ) k 1 (psi k p φ 1) v)
    (M : HolderModel n (Real.tan θ) α 4 ℝ) (N : HolderModel n (Real.tan θ) α 2 ℝ)
    (H : HolderModel n (Real.tan θ) α 3 ℝ) :
    ∃ (O : Operators M N k) (F : FamilySystem O H p φ) (C c δ : ℝ),
      Operators.Margin M k p φ C c δ ∧
      ∀ r > C, SectionSix F hθ r c δ := by
  have hr : RangeCondition (Real.tan θ) α := ⟨hθ.tan_pos,ha,ha'⟩
  obtain ⟨O⟩ := operators_nonempty M N k hr
  obtain ⟨F⟩ := family_nonempty O H hk hkn hφ.smooth hφ.pos hφ.even p
  obtain ⟨C,c,δ,h⟩ := Operators.margin_exists M hk hkn hp hpk hθ hφ hr
  refine ⟨O,F,C,c,δ,h,?_⟩
  intro r hr'
  obtain ⟨t,Q,hQ⟩ := hshift O hθ (diskModel _ _ _ 4) (diskModel _ _ _ 0)
    (diskModel _ _ _ 1) hk hkn r c δ h.gap
  obtain ⟨D,hD⟩ := J_exists (diskModel _ _ _ 2) (diskModel _ _ _ 3) (diskModel _ _ _ 0)
    (diskModel _ _ _ 1) (stereoRange O hθ)
  exact ⟨t,D,Q,hD,hQ,degree_of_initial F h hr' hk hkn hp hpk hθ hφ hv he hs hD hQ⟩

end CapillaryLp.DiskSpace.LLN
