import CapillaryLp.LLNLinearRemainder
import CapillaryLp.LLNDominated
import CapillaryLp.LLNSecond

/-! # The shifted operator is a compact perturbation of a product -/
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

variable {B₀ : M.Even →L[ℝ] Input N H} {D₀ : Input N H →L[ℝ] Output G L}
    {Q : M.Even →L[ℝ] Output G L}

theorem lower_dominated [CompleteSpace Y] (H : HolderModel n R α 3 ℝ)
    (hr : RangeCondition R α) {T : M.Even →L[ℝ] Y}
    (hb : ∀ (I : Type) (z : I → M.Even),
      UniformRegular R α 3 (fun i => rep M hr (z i)) → ∃ C : ℝ, ∀ i, ‖T (z i)‖ ≤ C) :
    IsCompactOperator T := by
  obtain ⟨B,hB⟩ := M.lowerMap H hr (by decide)
  have hi : Function.Injective B := by
    intro s v he
    exact M.ext_even hr.pos ((hB s).symm.trans (by rw [he]; exact hB v))
  have hk := M.lower_compact H hr (by decide) (S:=closedBall 0 1) (B:=1)
    (fun z hz => mem_closedBall_zero_iff.mp hz) hB
  apply dominated_compact hi hk
  let I := {x : M.Even // ‖B x‖ ≤ 1}
  have hh := UniformRegular.even_bound H hr (z:=fun i : I => B i.val) (B:=1) (fun i => i.2)
  exact hb I (fun i => i.val) (hh.congr fun i => (hB _).trans (rep_eq hr _))

theorem lower_boundary (hr : RangeCondition R α) {c : ℝ} {B₁ : M.Even →L[ℝ] Input N H}
    (h : IsSecond A d c B₀) (h' : IsSecond A d 1 B₁) :
    IsCompactOperator (B₀ - B₁) := by
  obtain ⟨B,hB⟩ := M.lowerMap H hr (by decide)
  have hk := M.lower_compact H hr (by decide) (S:=closedBall 0 1) (B:=1)
    (fun z hz => mem_closedBall_zero_iff.mp hz) hB
  have hc : IsCompactOperator B :=
    (isCompactOperator_iff_exists_mem_nhds_isCompact_closure_image _).mpr
      ⟨_,closedBall_mem_nhds _ zero_lt_one,hk⟩
  let L : H.Even →L[ℝ] Input N H := (0 : H.Even →L[ℝ] N.Even).prod ((c-1) • H.trace)
  have he : B₀ - B₁ = L ∘L B := by
    refine ContinuousLinearMap.ext fun s => Prod.ext ?_ ?_
    · have h₀ := h.first s _ (rep4 hr s) (rep_eq hr s)
      have h₁ := h'.first s _ (rep4 hr s) (rep_eq hr s)
      exact sub_eq_zero.mpr (N.ext_even hr.pos (h₀.trans h₁.symm))
    apply H.boundary_ext
    intro x
    change H.boundaryAt x ((B₀ s).2 - (B₁ s).2) = H.boundaryAt x ((c-1) • H.trace (B s))
    have hx := mem_disk.mpr x.2.le
    rw [map_sub,map_smul,h.second s _ (rep4 hr s) (rep_eq hr s),
      h'.second s _ (rep4 hr s) (rep_eq hr s),boundaryAt_trace,atRim_apply,hB _ hx,
      rep_eq hr s hx,smul_eq_mul]
    ring
  rw [he]
  exact hc.clm_comp L

def plusBoundary (d : ℝ) (u : E n → ℝ) (x : E n) :=
  fderiv ℝ u x (d • x) + 1 * u x

theorem plus_c2 (hu : C4 R u) (d : ℝ) : C2 R (plusBoundary d u) :=
  fun _ hz => (((hu _ hz).fderiv_right (m:=2) (by norm_num)).clm_apply
    (contDiffAt_id.const_smul d)).add (contDiffAt_const.mul (hu.c3.c2 _ hz))

theorem plus_cancellation (hr : RangeCondition R α) (hu : C4 R u) (hx : ‖x‖ = R) (d t : ℝ) :
    T R (plusBoundary d u) x - P₃ R (fun z => d • z) t u x = boundaryRemainder R d (-1) t u x := by
  have he : plusBoundary d u = fun z => fderiv ℝ u z (d • z) - (-1) * u z := by
    funext z
    simp [plusBoundary]
  rw [he]
  exact boundary_cancellation hr.pos hu.c3 hx d (-1) t

variable (hr : RangeCondition R α) (ha : Regular R α 2 A) (hd : ContDiff ℝ 2 A)
    (hB : IsSecond A d 1 B₀) (hD : IsJ D₀) (hQ : IsP A (fun x => d • x) t Q)
include hr ha hd hB hD hQ

set_option maxHeartbeats 600000 in
theorem comparison_compact : IsCompactOperator (D₀ ∘L B₀ - Q) := by
  apply lower_dominated H hr
  intro I z h
  let w (i : I) := rep M hr (z i)
  let Y (i : I) := D₀ (B₀ (z i)) - Q (z i)
  have hc (i : I) : C4 R (w i) := rep4 hr _
  have he (i : I) := rep_eq hr (z i)
  have he' (i : I) := hB.first _ _ (hc i) (he i)
  have hu (i : I) := linear_c2 hd (hc i)
  have hp (i : I) := hQ.boundary _ _ (hc i) (he i)
  obtain ⟨h₁,h₂⟩ := linear_remainders hr ha hd hc h t
  have h₃ := boundary_holder hr (fun i => (hc i).c3.c2) h d (-1) t
  obtain ⟨a,ha⟩ := norm_even G hr (z:=fun i => (Y i).1) (h₁.congr (by
    intro i x hx
    dsimp only [Y,Prod.fst_sub,Prod.snd_sub]
    rw [← G.atPoint_apply ⟨x,hx⟩,map_sub,G.atPoint_apply,G.atPoint_apply,
      hD.first _ _ _ (hu i) (he' i) hx,hQ.first _ _ (hc i) (he i) hx]))
  obtain ⟨b,hb⟩ := norm_trace L hr (z:=fun i => (Y i).2.1) h₂ (by
    intro i x
    dsimp only [Y,Prod.fst_sub,Prod.snd_sub]
    rw [map_sub,hD.second _ _ _ (hu i) (he' i)]
    exact congrArg (fun z => S₂ R (linearOp A (w i)) x - z) (congrArg Prod.fst (hp i x)))
  obtain ⟨c,hc'⟩ := norm_trace L hr (z:=fun i => (Y i).2.2) h₃ (by
    intro i x
    dsimp only [Y,Prod.fst_sub,Prod.snd_sub]
    rw [map_sub,hD.third _ _ _ (plus_c2 (hc i) d) (hB.second _ _ (hc i) (he i)),
      ← plus_cancellation hr (hc i) x.property]
    exact congrArg (fun z => T R (plusBoundary d (w i)) x - z) (congrArg Prod.snd (hp i x)))
  refine ⟨max a (max b c),fun i => ?_⟩
  change ‖Y i‖ ≤ _
  rw [Prod.norm_def,Prod.norm_def]
  exact max_le_max (ha i) (max_le_max (hb i) (hc' i))

theorem fourth_iso (hi : B₀.IsInvertible) (hj : D₀.IsInvertible)
    (hinj : Function.Injective Q) : Q.IsInvertible := by
  have he : (D₀ ∘L B₀).IsInvertible := by
    obtain ⟨e,he⟩ := hi
    obtain ⟨f,hf⟩ := hj
    exact ⟨e.trans f,by rw [← he,← hf]; rfl⟩
  exact compact_perturbation he (comparison_compact hr ha hd hB hD hQ) hinj

end LLN

end CapillaryLp.DiskSpace
