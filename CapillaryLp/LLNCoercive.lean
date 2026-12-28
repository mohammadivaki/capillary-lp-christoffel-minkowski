import CapillaryLp.LLNSegment
import CapillaryLp.LLNClassical

/-! # The method of continuity for the even oblique problem -/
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

open CapillaryLp.LLN

variable {l l' b b' : ℝ} {A' : E n → DualMat n}
    {B₀ B₁ : M.Even →L[ℝ] Input N H}

def ObliqueBound (n : ℕ) (R : ℝ) (α : ℝ≥0) (d : ℝ) : Prop :=
  ∀ {I : Type} {A : E n → DualMat n} {l b : ℝ}, 0 < l → l ≤ b →
    (∀ x ∈ disk n R, EllipticBounds l b (A x)) → Regular R α 2 A → ContDiff ℝ 2 A →
    ∀ U V : I → E n → ℝ, (∀ i, C4 R (U i)) → (∀ i, Regular R α 4 (U i)) →
      UniformRegular R α 2 (fun i => linearOp A (U i)) → UniformRegular R α 3 V →
      (∀ i x, ‖x‖ = R → fderiv ℝ (U i) x (d • x) + U i x = V i x) → UniformRegular R α 4 U

theorem oblique_coercive (hn : 2 ≤ n) (hr : RangeCondition R α) (hd : 0 < d)
    (hest : ObliqueBound n R α d) (hl : 0 < l) (hb : l ≤ b)
    (hell : ∀ x ∈ disk n R, EllipticBounds l b (A x))
    (ha : Regular R α 2 A) (ha' : ContDiff ℝ 2 A) (h : IsSecond A d 1 B₀) :
    ∃ C : ℝ, ∀ x, ‖x‖ ≤ C * ‖B₀ x‖ := by
  apply coercive (h.inj hn hr hd hl hell)
  let I := {x : M.Even // ‖B₀ x‖ ≤ 1}
  have hh (i : I) : ‖(B₀ i.val).1‖ ≤ 1 ∧ ‖(B₀ i.val).2‖ ≤ 1 :=
    max_le_iff.mp ((Prod.norm_def (B₀ i.val)) ▸ (show ‖B₀ i.val‖ ≤ 1 from i.2))
  have hf := UniformRegular.even_bound N hr (z:=fun i : I => (B₀ i.val).1)
    (fun i => (hh i).1)
  obtain ⟨V,hV,hv⟩ := boundary_lift_bound (z:=fun i : I => (B₀ i.val).2) hr (fun i => (hh i).2)
  let U (i : I) := rep M hr i.val
  have hc (i : I) : C4 R (U i) := rep4 hr _
  have hu := hest hl hb hell ha ha' U V hc (fun i => rep_regular hr _)
    (hf.congr fun i => h.first _ _ (hc i) (rep_eq hr _)) hV (by
      intro i x hx
      rw [← hv i ⟨x,hx⟩,h.second _ _ (hc i) (rep_eq hr _),one_mul])
  exact norm_even M hr (z:=fun i : I => i.val) (hu.congr fun i => (rep_eq hr i.val).symm)

private theorem mix_cd (h : ContDiff ℝ 2 f) (h' : ContDiff ℝ 2 f') (t : ℝ) :
    ContDiff ℝ 2 (fun x => (1-t) • f x + t • f' x) :=
  (h.const_smul (1-t)).add (h'.const_smul t)

theorem oblique_from_reference (hn : 2 ≤ n) (hr : RangeCondition R α) (hd : 0 < d)
    (hest : ObliqueBound n R α d) (hl : 0 < l) (hb : l ≤ b)
    (hell : ∀ x ∈ disk n R, EllipticBounds l b (A x))
    (ha : Regular R α 2 A) (ha' : ContDiff ℝ 2 A) (he : ∀ x ∈ disk n R, A (-x) = A x)
    (h : IsSecond A d (-d) B₀) (hi : B₀.IsInvertible)
    (hl' : 0 < l') (_hb' : l' ≤ b')
    (hell' : ∀ x ∈ disk n R, EllipticBounds l' b' (A' x))
    (hf : Regular R α 2 A') (hf' : ContDiff ℝ 2 A') (h' : IsSecond A' d 1 B₁) :
    B₁.IsInvertible := by
  obtain ⟨B,hB⟩ := second_exists M N H hr ha he d 1
  have hh := compact_perturbation hi (lower_boundary hr h hB) (hB.inj hn hr hd hl hell)
  refine along_segment hh ?_ (h'.inj hn hr hd hl' hell')
  intro t ht
  have hm := (min_le_left l l').trans (hb.trans (le_max_left b b'))
  have hc : ContDiff ℝ 2 (blend A A' t) := mix_cd ha' hf' t
  exact oblique_coercive hn hr hd hest (lt_min hl hl') hm
    (fun x hx => blend_elliptic (hell x hx) (hell' x hx) ht)
    (blend_regular hr ha hf t) hc (hB.blend h' t)

end LLN

end CapillaryLp.DiskSpace
