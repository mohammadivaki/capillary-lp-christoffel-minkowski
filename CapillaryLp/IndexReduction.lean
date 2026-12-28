import CapillaryLp.IndexDerivative

/-! # Reduction of the full equation to the homogeneous boundary condition -/
noncomputable section

open Set Metric Filter Topology Dynamics

namespace CapillaryLp.Index

variable {X Y Z : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {U : Set X} {I : Set ℝ} {F : ℝ × X → Y} {A : ℝ × X → X}
    {p q : ℝ} {x x₀ : X}

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]

namespace Reference

variable (T : Reference X Y Z) {J : Y →L[ℝ] V} {L : X → Y →L[ℝ] V}

def sectionSet (U : Set X) := closure U ∩ {x | T.B x = 0}

theorem section_closed : IsClosed (T.sectionSet U) :=
  isClosed_closure.inter (isClosed_eq T.B.continuous continuous_const)

def equation (F : ℝ × X → Y) (z : ℝ × X) : Y × Z := (F z,T.B z.2)

theorem equation_zero : T.equation F (q,x) = 0 ↔ F (q,x) = 0 ∧ T.B x = 0 :=
  Prod.mk.injEq _ _ _ _ |>.to_iff

/-- On the homogeneous subspace we normalize the equation by the frozen operator.
The extension takes its values in this subspace as well. -/
theorem extend_step [CompleteSpace X] (hp : 1 ≤ p) (hu : IsOpen U)
    (hx : x₀ ∈ U) (hb : T.B x₀ = 0)
    (ha : ContinuousOn A (Icc 1 p ×ˢ T.sectionSet U))
    (hk : IsCompact (closure (A '' (Icc 1 p ×ˢ T.sectionSet U))))
    (he : ∀ z ∈ Icc 1 p ×ˢ T.sectionSet U, T.B (A z) = 0)
    (hd : HasFDerivAt (fun x => A (1,x)) (0 : X →L[ℝ] X) x₀) :
    ∃ G : ℝ × X → X, Continuous G ∧ IsCompact (closure (range G)) ∧
      EqOn G A (Icc 1 p ×ˢ T.sectionSet U) ∧ (∀ z, T.B (G z) = 0) ∧
      HasFDerivAt (fun x => G (1,x)) (0 : X →L[ℝ] X) x₀ := by
  let P (z : ℝ × X) := (z.1,T.proj z.2)
  have hc : Continuous P := continuous_fst.prodMk (T.proj.continuous.comp continuous_snd)
  let S := Icc 1 p ×ˢ T.sectionSet U
  have hc' : IsClosed (P ⁻¹' S) := (isClosed_Icc.prod T.section_closed).preimage hc
  have hf (z : ℝ × X) (hz : z ∈ S) : P z = z := Prod.ext rfl (T.project hz.2.2)
  have h1 := left_mem_Icc.mpr hp
  have h0 : (1,x₀) ∈ S := ⟨h1,subset_closure hx,hb⟩
  have hm : MapsTo P (P ⁻¹' S) S := fun _ h => h
  have hn : (P ⁻¹' S).Nonempty := ⟨(1,x₀),show P (1,x₀) ∈ S from (hf _ h0).symm ▸ h0⟩
  have hk' : IsCompact (closure ((A ∘ P) '' (P ⁻¹' S))) :=
    hk.of_isClosed_subset isClosed_closure (closure_mono (by
      rintro _ ⟨z,hz,rfl⟩
      exact ⟨P z,hm hz,rfl⟩))
  obtain ⟨G,hG,hkG,hfG,hbG⟩ := extend_compact (B:=T.B) hc' hn (ha.comp hc.continuousOn hm)
    hk' (fun z hz => he _ (hm hz))
  refine ⟨G,hG,hkG,?_,hbG,?_⟩
  · intro z hz
    have hh : P z ∈ S := (hf _ hz).symm ▸ hz
    rw [hfG (show z ∈ P ⁻¹' S from hh),Function.comp_apply,hf _ hz]
  have hx' : T.proj x₀ = x₀ := T.project hb
  have hd' := (show HasFDerivAt (fun x => A (1,x)) (0 : X →L[ℝ] X) (T.proj x₀)
    by rwa [hx']).comp x₀ T.proj.hasFDerivAt
  rw [ContinuousLinearMap.zero_comp] at hd'
  apply hd'.congr_of_eventuallyEq
  filter_upwards [T.proj.continuous.continuousAt.preimage_mem_nhds
    (hu.mem_nhds (hx'.symm ▸ hx))] with x hx''
  exact hfG (show (1,x) ∈ P ⁻¹' S from ⟨h1,subset_closure hx'',T.right _⟩)

end Reference

end CapillaryLp.Index
