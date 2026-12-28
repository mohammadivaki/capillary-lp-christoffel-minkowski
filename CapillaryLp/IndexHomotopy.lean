import CapillaryLp.IndexExtension

/-! # The Leray–Schauder index along a compact homotopy -/
noncomputable section

open Set Metric Filter Topology Dynamics

namespace CapillaryLp.Index

variable {X Y Z : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {U : Set X} {I : Set ℝ} {F : ℝ × X → Y} {A : ℝ × X → X}
    {p q : ℝ} {x x₀ : X}

/-- The fixed point equation on the closure, including the boundary condition. -/
structure Reduction (I : Set ℝ) (U : Set X) (F : ℝ × X → Y) (A : ℝ × X → X) : Prop where
  isOpen : IsOpen U
  cont : Continuous A
  compact : IsCompact (closure (range A))
  fixed : ∀ q ∈ I, ∀ x ∈ closure U, A (q,x) = x ↔ F (q,x) = 0
  interior : ∀ q ∈ I, ∀ x ∈ closure U, F (q,x) = 0 → x ∈ U

def index (U : Set X) (A : ℝ × X → X) (q : ℝ) :=
  leraySchauderIndex (fun x => A (q,x)) U

namespace Reduction

def path (q t : ℝ) := 1 + t * (q-1)

theorem path_mem (hq : q ∈ Icc 1 p) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
    path q t ∈ Icc 1 p := by
  unfold path
  constructor <;> nlinarith [hq.1,hq.2,ht.1,ht.2]

variable (h : Reduction (Icc 1 p) U F A)
include h

omit [NormedSpace ℝ X] in
theorem admissible (hq : q ∈ Icc 1 p) :
    IsCompactAdmissibleHomotopyOn (fun t x => A (path q t,x)) U := by
  let G (z : ℝ × X) := A (path q z.1,z.2)
  have hc : Continuous G := h.cont.comp (by unfold path; fun_prop)
  refine ⟨h.isOpen,hc.continuousOn,h.compact.of_isClosed_subset isClosed_closure
    (closure_mono ?_),?_⟩
  · rintro _ ⟨z,_,rfl⟩
    exact ⟨(path q z.1,z.2),rfl⟩
  let S := (Icc (0:ℝ) 1 ×ˢ (closure U ∩ closure (range A))) ∩ {z | G z = z.2}
  have hs : IsCompact S := (isCompact_Icc.prod
    (h.compact.inter_left isClosed_closure)).inter_right (isClosed_eq hc continuous_snd)
  have he : {x ∈ U | ∃ t ∈ Icc (0:ℝ) 1, A (path q t,x) = x} = Prod.snd '' S := by
    ext x
    constructor
    · rintro ⟨hx,t,ht,hf⟩
      exact ⟨(t,x),⟨⟨ht,subset_closure hx,subset_closure ⟨(path q t,x),hf⟩⟩,hf⟩,rfl⟩
    rintro ⟨⟨t,x⟩,⟨⟨ht,hx,_⟩,hf⟩,rfl⟩
    have hm := path_mem hq ht
    exact ⟨h.interior _ hm x hx ((h.fixed _ hm x hx).mp hf),t,ht,hf⟩
  exact he.symm ▸ hs.image continuous_snd

omit [NormedSpace ℝ X] in
theorem slice (hq : q ∈ Icc 1 p) : IsCompactAdmissibleOn (fun x => A (q,x)) U := by
  simpa only [path,one_mul,add_sub_cancel] using
    (h.admissible hq).at_mem (right_mem_Icc.mpr zero_le_one)

theorem invariant (hq : q ∈ Icc 1 p) : index U A q = index U A 1 := by
  simpa only [index,path,one_mul,add_sub_cancel,zero_mul,add_zero] using
    (leraySchauderIndex_homotopy (h.admissible hq)).symm

theorem exists_zero (hq : q ∈ Icc 1 p) (h₁ : index U A 1 ≠ 0) : ∃ x ∈ U, F (q,x) = 0 := by
  obtain ⟨x,hx,hf⟩ := exists_fixedPoint_of_leraySchauderIndex_ne_zero (h.slice hq)
    ((h.invariant hq).trans_ne h₁)
  exact ⟨x,hx,(h.fixed _ hq x (subset_closure hx)).mp hf⟩

end Reduction

end CapillaryLp.Index
