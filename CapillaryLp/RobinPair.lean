import CapillaryLp.RobinReflection

/-! # The shifted linearization with arbitrary even boundary data -/

noncomputable section

open Set Metric Filter Topology TauCeti
open scoped NNReal ContDiff

namespace CapillaryLp.DiskSpace

open HolderModel

variable {n k : ℕ} {R d : ℝ} {α : ℝ≥0} {u : E n → ℝ}
    {M : HolderModel n R α 2 ℝ} {N : HolderModel n R α 0 ℝ}
    {J : HolderModel n R α 1 ℝ}

/-- The interior operator in the affine chart acts on the lift of the support.
The boundary component is the trace of the outward Robin operator. -/
structure RobinPair (M : HolderModel n R α 2 ℝ) (N : HolderModel n R α 0 ℝ)
    (J : HolderModel n R α 1 ℝ) (k : ℕ) (u : E n → ℝ) (d : ℝ)
    (L : M.Even →L[ℝ] N.Even × J.Boundary) : Prop where
  eval : ∀ z v, C2 R v → EqOn (M.function z) v (disk n R) →
    EqOn (N.function (L z).1) (shiftedSigma k d u v) (disk n R) ∧
    ∀ x : Rim n R, J.boundaryAt x (L z).2 = boundaryOp (conormalFactor R) v x

theorem Background.robin_pair (h : Background R k u) (hr : RangeCondition R α)
    (M : HolderModel n R α 2 ℝ) (N : HolderModel n R α 0 ℝ)
    (J : HolderModel n R α 1 ℝ) : ∃ L, RobinPair M N J k u 0 L := by
  have hd := sigmaOperator_data hr.pos h.smooth h.even k
  obtain ⟨L,hL⟩ := relation_map (observed M (sigmaOperator k u) (conormalFactor R))
    (reported N J) (hd.forward_iso M N J hr)
  refine ⟨L,⟨fun z v hv hz => ?_⟩⟩
  obtain ⟨hf,hg⟩ := (agreesWith_iff M N J hr.pos hv hz _).mp (hL z)
  exact ⟨fun x hx => by rw [shiftedSigma,zero_mul,zero_mul,sub_zero,hf hx],
    fun x => (hg x).symm⟩

namespace RobinPair

variable {L : M.Even →L[ℝ] N.Even × J.Boundary}

/-- Only the interior component changes under the shift. The inclusion
from order two into order zero is compact at the same Hölder exponent. -/
theorem compact_shift (hL : RobinPair M N J k u 0 L) (h : Background R k u)
    (hr : RangeCondition R α) (d : ℝ) :
    ∃ B, RobinPair M N J k u d B ∧ (∀ z, (B z).2 = (L z).2) ∧ IsCompactOperator (B - L) := by
  obtain ⟨P,hP⟩ := M.lowerMap N hr (by decide)
  have hc : IsCompactOperator P :=
    (isCompactOperator_iff_exists_mem_nhds_isCompact_closure_image _).mpr
      ⟨_,closedBall_mem_nhds _ zero_lt_one,M.lower_compact N hr (by decide) (B:=1)
        (fun _ hz => mem_closedBall_zero_iff.mp hz) hP⟩
  let c (x : E n) := -d * (sigma k u x / u x)
  have hs : Smooth R c := fun x hx => contDiffAt_const.mul
    ((h.smooth_sigma _ hx).div (h.smooth _ hx) (h.pos _ hx).ne')
  have he : EvenOn R c := by
    intro x hx
    simp only [c,← jetValue_hess,jetValue,sigmaFactor,w_neg,h.even x hx,
      hess_even hr.pos h.cap.reg h.even hx,
      hess_even hr.pos (w_reg n R) (fun y _ => w_neg y) hx]
  obtain ⟨a,ha⟩ := N.of_even hr.low (regular_smooth hr.high.le hs 0) he
  obtain ⟨T,hT⟩ := N.bilinear hr
  let K : N.Even →L[ℝ] N.Even × J.Boundary := (T a).prod 0
  refine ⟨L + K ∘L P,⟨?_⟩,fun z => add_zero _,?_⟩
  · intro z v hv hz
    obtain ⟨hf,hg⟩ := hL.eval z v hv hz
    refine ⟨fun x hx => ?_,fun x => ?_⟩
    · change N.function ((L z).1 + T a (P z)) x = _
      rw [← N.atPoint_apply ⟨x,hx⟩,map_add,N.atPoint_apply,N.atPoint_apply,
        hf hx,hT _ _ hx]
      simp only [ha hx,hP z hx,hz hx]
      unfold shiftedSigma c
      ring
    change J.boundaryAt x ((L z).2 + 0) = _
    rw [add_zero,hg]
  rw [add_sub_cancel_left]
  exact hc.clm_comp K

theorem injective (hL : RobinPair M N J k u d L) (h : Background R k u)
    (hr : RangeCondition R α) (hd : 0 ≤ d) (hk : d < k) : Function.Injective L := by
  apply (injective_iff_map_eq_zero _).mpr
  intro z hz
  obtain ⟨v,hv,_,he,hz'⟩ := M.representative hr (by decide) z
  obtain ⟨hf,hg⟩ := hL.eval z v hv hz'
  rw [hz,Prod.fst_zero] at hf
  have hb : Robin R v := by
    intro x hx
    have hg' := hg ⟨x,hx⟩
    rw [hz,Prod.snd_zero,map_zero,boundaryOp] at hg'
    have hp := div_pos (w_pos x) hr.pos
    exact sub_eq_zero.mp ((mul_eq_zero.mp hg'.symm).resolve_left hp.ne')
  have hv' := h.shifted_kernel hr.pos hd hk hv he hb
    (by simpa [HolderModel.function] using hf.symm)
  exact M.ext_even hr.pos (by simpa [HolderModel.function] using hz'.trans hv')

/-- Construct a classical solution for both components of the shifted equation.
Uniqueness for positive shifts will determine its parity. -/
theorem shifted_solution (hL : RobinPair M N J k u d L) (h : Background R k u)
    (hr : RangeCondition R α) (hd : 0 < d) (hk : d < k)
    (hb : ∀ g : J.Boundary, ∃ z, (L z).2 = g) (f : N.Even) (g : J.Boundary) :
    ∃ s, C2 R s ∧ Regular R α 2 s ∧ EqOn (shiftedSigma k d u s) (N.function f) (disk n R) ∧
      ∀ x : Rim n R, boundaryOp (conormalFactor R) s x = J.boundaryAt x g := by
  obtain ⟨z,hz⟩ := hb g
  obtain ⟨w₀,hw,hw',_,heq⟩ := M.representative hr (by decide) z
  obtain ⟨hi,hg⟩ := hL.eval z w₀ hw heq
  let a := f - (L z).1
  obtain ⟨v,hv,hv',_,hr',hf⟩ := h.shifted_solve hr hd.le hk (N.function_reg a) (N.parity a)
  refine ⟨v+w₀,fun _ hx => (hv _ hx).add (hw _ hx),hv'.add hw',fun x hx => ?_,fun x => ?_⟩
  · have hh := hf hx
    unfold a at hh
    rw [← N.atPoint_apply ⟨x,hx⟩,map_sub,N.atPoint_apply,N.atPoint_apply,hi hx] at hh
    rw [shiftedSigma,linearOp,Hess_add (hv _ hx) (hw _ hx),map_add,Pi.add_apply]
    simp only [shiftedSigma,linearOp] at hh
    linear_combination hh
  have hx := mem_disk.mpr x.2.le
  rw [← hz,hg x,boundaryOp,boundaryOp,fderiv_add (hv.diff hx) (hw.diff hx)]
  simp [hr' _ x.property]

/-- Reflection preserves the shifted problem. Restrict its inverse to even data. -/
theorem shifted_inverse (hL : RobinPair M N J k u d L) (h : Background R k u)
    (hr : RangeCondition R α) (hd : 0 < d) (hk : d < k)
    (hb : ∀ g : J.Boundary, ∃ z, (L z).2 = g) : L.IsInvertible := by
  refine ContinuousLinearMap.isInvertible_iff_bijective.mpr ⟨hL.injective h hr hd.le hk,?_⟩
  rintro ⟨f,g⟩
  obtain ⟨s,hs,hs',hf,hg⟩ := hL.shifted_solution h hr hd hk hb f g
  obtain ⟨b,_,he,hb'⟩ := J.boundary_rep g
  have hp := h.shifted_even hr.pos hd hk hs (N.parity f) he hf
    (fun x hx => (hg ⟨x,hx⟩).trans (hb' ⟨x,hx⟩))
  obtain ⟨y,hy⟩ := M.of_even hr.low hs' hp
  obtain ⟨hi,ht⟩ := hL.eval y s hs hy
  exact ⟨y,Prod.ext (N.ext_even hr.pos (hi.trans hf))
    (J.boundary_ext fun x => (ht x).trans (hg x))⟩

end RobinPair

end CapillaryLp.DiskSpace
