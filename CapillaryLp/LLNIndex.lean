import CapillaryLp.LLNReduction

/-! # The Leray–Schauder degree on the closed parameter cylinder -/
noncomputable section

open Set Metric Filter Topology Dynamics

namespace CapillaryLp.LLN

variable {X Y Z : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {U : Set X} {E : ℝ × X → Y} {J : Y →L[ℝ] Z} {P : X → X →L[ℝ] Z}
    {p q : ℝ} {x x₀ : X} {D : X →L[ℝ] Y}

open Index.Reduction

structure Homotopy (E : ℝ × X → Y) (J : Y →L[ℝ] Z) (P : X → X →L[ℝ] Z)
    (U : Set X) (p : ℝ) : Prop where
  isOpen : IsOpen U
  equation : ContinuousOn E (Icc 1 p ×ˢ closure U)
  cont : ContinuousOn P (closure U)
  aux : J.IsInvertible
  iso : ∀ x ∈ closure U, (P x).IsInvertible
  compact : IsCompact (closure (K E J P '' (Icc 1 p ×ˢ closure U)))
  interior : ∀ q ∈ Icc 1 p, ∀ x ∈ closure U, E (q,x) = 0 → x ∈ U

namespace Homotopy

variable (h : Homotopy E J P U p)
include h

theorem no_boundary_zero (hq : q ∈ Icc 1 p) (hx : x ∈ frontier U) : Φ E J P q x ≠ 0 := by
  intro hf
  exact hx.2 (h.isOpen.interior_eq.symm ▸ h.interior _ hq x hx.1
    ((phi_zero_iff (h.iso _ hx.1) h.aux).mp hf))

theorem fixed (hx : x ∈ closure U) : fixedMap E J P (q,x) = x ↔ E (q,x) = 0 :=
  fixed_iff (h.iso _ hx) h.aux

variable [CompleteSpace X]

theorem admissible (hq : q ∈ Icc 1 p) :
    IsCompactAdmissibleHomotopyOn (fun t x => fixedMap E J P (path q t,x)) U := by
  let G (z : ℝ × X) := fixedMap E J P (path q z.1,z.2)
  let W := Icc 1 p ×ˢ closure U
  let V := Icc (0:ℝ) 1 ×ˢ closure U
  let B := (fun x : X => -x) '' closure (K E J P '' W)
  have hk : IsCompact B := h.compact.image continuous_neg
  have hc : ContinuousOn G V := (K_continuousOn (J:=J) h.equation h.cont h.iso).neg.comp
    (f:=fun z : ℝ × X => (path q z.1,z.2)) (by unfold path; fun_prop)
      (fun _ hz => ⟨path_mem hq hz.1,hz.2⟩)
  have hb : ∀ z ∈ V, G z ∈ B := fun z hz => ⟨_,subset_closure
    ⟨(path q z.1,z.2),⟨path_mem hq hz.1,hz.2⟩,rfl⟩,rfl⟩
  have hv : Icc (0:ℝ) 1 ×ˢ U ⊆ V := fun _ hz => ⟨hz.1,subset_closure hz.2⟩
  refine ⟨h.isOpen,hc.mono hv,hk.of_isClosed_subset isClosed_closure
    (closure_minimal (image_subset_iff.mpr fun z hz => hb z (hv hz)) hk.isClosed),?_⟩
  let L := Icc (0:ℝ) 1 ×ˢ (closure U ∩ B)
  have hl : IsCompact L := isCompact_Icc.prod (hk.inter_left isClosed_closure)
  have hs : IsCompact {z ∈ L | G z = z.2} := hl.of_isClosed_subset
    (hl.isClosed.isClosed_eq (hc.mono fun _ hz => ⟨hz.1,hz.2.1⟩) continuous_snd.continuousOn)
    (fun _ hz => hz.1)
  have he : {x ∈ U | ∃ t ∈ Icc (0:ℝ) 1, fixedMap E J P (path q t,x) = x} =
      Prod.snd '' {z ∈ L | G z = z.2} := by
    ext x
    constructor
    · rintro ⟨hx,t,ht,hf⟩
      have hh := hb (t,x) ⟨ht,subset_closure hx⟩
      have he : G (t,x) = x := hf
      rw [he] at hh
      exact ⟨(t,x),⟨⟨ht,subset_closure hx,hh⟩,hf⟩,rfl⟩
    rintro ⟨⟨t,x⟩,⟨⟨ht,hx,_⟩,hf⟩,rfl⟩
    exact ⟨h.interior _ (path_mem hq ht) x hx ((h.fixed hx).mp hf),t,ht,hf⟩
  exact he.symm ▸ hs.image continuous_snd

theorem slice (hq : q ∈ Icc 1 p) : IsCompactAdmissibleOn (fun x => fixedMap E J P (q,x)) U := by
  simpa only [path,one_mul,add_sub_cancel] using
    (h.admissible hq).at_mem (right_mem_Icc.mpr zero_le_one)

theorem invariant (hq : q ∈ Icc 1 p) : degree E J P U q = degree E J P U 1 := by
  simpa only [degree,path,one_mul,add_sub_cancel,zero_mul,add_zero] using
    (leraySchauderIndex_homotopy (h.admissible hq)).symm

theorem exists_zero (hq : q ∈ Icc 1 p) (h₁ : degree E J P U 1 ≠ 0) : ∃ x ∈ U, E (q,x) = 0 := by
  obtain ⟨x,hx,hf⟩ := exists_fixedPoint_of_leraySchauderIndex_ne_zero (h.slice hq)
    ((h.invariant hq).trans_ne h₁)
  exact ⟨x,hx,(h.fixed (subset_closure hx)).mp hf⟩

end Homotopy

end CapillaryLp.LLN
