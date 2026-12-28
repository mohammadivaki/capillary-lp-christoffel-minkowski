import CapillaryLp.RobinFredholm

/-! # The two Hölder isomorphisms of Lemma 6.1 -/

noncomputable section

open Set Metric Filter Topology TauCeti
open scoped NNReal ContDiff

namespace CapillaryLp.DiskSpace

open Wide HolderModel

variable {n k m : ℕ} {R θ : ℝ} {α : ℝ≥0} {u : E n → ℝ}

private theorem robin_sub {v w B : E n → ℝ} (hp : Positive R B)
    (hv : C2 R v) (hw : C2 R w)
    (hb : ∀ x, ‖x‖ = R → boundaryOp B v x = boundaryOp B w x) : Robin R (v-w) := by
  intro x hx
  have hm := mem_disk.mpr hx.le
  have hh := mul_left_cancel₀ (hp _ hm).ne' (show B x * _ = B x * _ from hb x hx)
  rw [fderiv_sub (hv.diff hm) (hw.diff hm)]
  change fderiv ℝ v x x - fderiv ℝ w x x = v x - w x
  linarith

/-- The full inverse at order two, with the boundary datum prescribed independently. -/
theorem Background.full_second (h : Background (Real.tan θ) k u) (hθ : Acute θ)
    (hr : RangeCondition (Real.tan θ) α) :
    InverseData (Real.tan θ) α 0 (sigmaOperator k u) (conormalFactor (Real.tan θ)) := by
  let R := Real.tan θ
  let M := diskModel n R α 2
  let N := diskModel n R α 0
  let J := diskModel n R α 1
  obtain ⟨L,hL⟩ := h.robin_pair hr M N J
  have hi := hL.full_isomorphism h hθ hr (diskModel _ _ _ 2)
    (diskModel _ _ _ 0) (diskModel _ _ _ 1)
  have hd := sigmaOperator_data hr.pos h.smooth h.even k
  refine ⟨hd,?_,?_⟩
  · intro f g hf he hg he'
    obtain ⟨a,ha⟩ := N.of_even hr.low hf he
    obtain ⟨b,hb⟩ := J.of_even hr.low hg he'
    obtain ⟨z,hz⟩ := hi.bijective.2 (a,J.trace b)
    obtain ⟨v,hv,hv',hev,heq⟩ := M.representative hr (by decide) z
    obtain ⟨h₁,h₂⟩ := hL.eval z v hv heq
    refine ⟨v,hv,hv',hev,fun x hx => ?_,fun x hx => ?_⟩
    · have hp := h₁ hx
      rw [hz,Prod.fst,shiftedSigma,zero_mul,zero_mul,sub_zero] at hp
      exact hp.symm.trans (ha hx)
    have hp := h₂ ⟨x,hx⟩
    rw [hz,Prod.snd,J.boundaryAt_trace,J.atRim_apply] at hp
    exact hp.symm.trans (hb (mem_disk.mpr hx.le))
  intro v w hv hw he he' hl hb
  have hc : C2 R (v-w) := fun _ hx => (hv _ hx).sub (hw _ hx)
  have hs : EvenOn R (v-w) := fun x hx => by rw [Pi.sub_apply,Pi.sub_apply,he _ hx,he' _ hx]
  have ht := robin_sub hd.pos hv hw hb
  have hz : EqOn (linearOp (sigmaOperator k u) (v-w)) 0 (disk n R) := by
    intro x hx
    rw [linearOp,Hess_sub (hv _ hx) (hw _ hx),map_sub]
    exact sub_eq_zero.mpr (hl hx)
  exact fun _ hx => sub_eq_zero.mp (h.kernel hr.pos _ hc hs ht hz hx)

/-- For data of orders two and three, the solution already obtained at
order two belongs to order four. Subtract an extension of the boundary
datum only when applying the homogeneous boundary regularity estimate. -/
theorem Background.full_fourth (h : Background R k u) (hr : RangeCondition R α)
    (hi : InverseData R α 0 (sigmaOperator k u) (conormalFactor R)) :
    InverseData R α 2 (sigmaOperator k u) (conormalFactor R) := by
  refine ⟨hi.toOperatorData,?_,hi.unique⟩
  intro f g hf he hg he'
  obtain ⟨v,hv,hv',hev,hl,hb⟩ := hi.exists_sol f g hf.down.down he hg.down.down he'
  obtain ⟨w,hw,hw',_,ht⟩ := hi.lift hr hg he'
  have hc : C2 R (v-w) := fun _ hx => (hv _ hx).sub (hw _ hx)
  have hr' := robin_sub hi.pos hv hw (fun x hx => (hb x hx).trans (ht x hx).symm)
  have hf' : Regular R α 2 (linearOp (sigmaOperator k u) (v-w)) := by
    refine (hf.sub (hi.linear_reg hr hw hw')).congr ?_
    intro x hx
    rw [linearOp,Hess_sub (hv _ hx) (hw _ hx),map_sub]
    exact congrArg (· - linearOp (sigmaOperator k u) w x) (hl hx).symm
  have ha := sigmaOperator_principal hr h.smooth h.even h.cap h.low h.high
  have hs := linear_four hr (lt_of_le_of_lt (Nat.zero_le k) h.high)
    ha hi.smooth hc hr' (hv'.sub hw'.down.down) hf'
  exact ⟨v,hv,by simpa only [Pi.sub_apply,sub_add_cancel] using hs.add hw',hev,hl,hb⟩

theorem Background.full_inverse (h : Background (Real.tan θ) k u) (hθ : Acute θ)
    (hr : RangeCondition (Real.tan θ) α) (hm : m = 2 ∨ m = 4) :
    InverseData (Real.tan θ) α (m-2) (sigmaOperator k u) (conormalFactor (Real.tan θ)) := by
  have hi := h.full_second hθ hr
  rcases hm with rfl|rfl
  · exact hi
  exact h.full_fourth hr hi

/-- The linearization at the even solution for q = 1, including the boundary term. -/
theorem lemma_6_1 {φ : E n → ℝ} {X : E n → Space n} (hθ : Acute θ)
    (hk : 1 ≤ k) (hkn : k < n) (hα : 0 < α) (hα' : α < 1) (hm : m = 2 ∨ m = 4)
    (hX : GeometricSolution θ k 1 φ X) :
    LinearizedIso (Real.tan θ) k α (m-2) (affineSupport X) := by
  have hs := hX.solves (lt_of_le_of_lt (Nat.zero_le k) hkn) hθ hkn.le
  have h : Background (Real.tan θ) k (affineSupport X) :=
    ⟨hk,hkn,hX.gauss.affine_smooth,hs.cap,hs.pos,affine_even hX.even⟩
  have hr : RangeCondition (Real.tan θ) α := ⟨hθ.tan_pos,hα,hα'⟩
  have hh := h.full_inverse hθ hr hm
  obtain ⟨L,hL⟩ := hh.spherical (diskModel _ _ _ _) (diskModel _ _ _ _)
    (diskModel _ _ _ _) hr
  refine ⟨L,fun z v hv he => ?_⟩
  obtain ⟨hf,hg⟩ := hL z v hv he
  constructor
  · intro x hx
    have hc := spherical_variation h.high.le (support_cd2 (h.cap.reg _ hx)) (hv _ hx)
    rwa [lift_support,hf hx] at hc
  intro x
  have hx := mem_disk.mpr x.2.le
  have hc := conormal_variation hr.pos (cd2_diff (support_cd2 (h.cap.reg _ hx))) (hv.diff hx)
  rwa [hg x] at hc

private theorem sameOrder (M N : HolderModel n R α m ℝ) (hr : RangeCondition R α) :
    ∃ T : M.Even ≃L[ℝ] N.Even, ∀ z, EqOn (M.function z) (N.function (T z)) (disk n R) := by
  obtain ⟨T,hT⟩ := M.lowerMap N hr le_rfl
  have hi : Function.Injective T := fun a b hab =>
    M.ext_even hr.pos ((hT a).symm.trans (by rw [hab]; exact hT b))
  have hs : Function.Surjective T := by
    intro b
    obtain ⟨a,ha⟩ := M.of_even hr.low (N.function_reg b) (N.parity b)
    exact ⟨a,N.ext_even hr.pos ((hT a).trans ha)⟩
  exact ⟨ContinuousLinearEquiv.ofBijective T (LinearMap.ker_eq_bot.mpr hi)
    (LinearMap.range_eq_top.mpr hs),fun z => (hT z).symm⟩

private theorem sameTrace (M N : HolderModel n R α m ℝ) (hr : RangeCondition R α) :
    ∃ T : M.Boundary ≃L[ℝ] N.Boundary, ∀ z x, M.boundaryAt x z = N.boundaryAt x (T z) := by
  obtain ⟨T,hT⟩ := sameOrder M N hr
  have ht (z : M.Even) (x : Rim n R) :
      M.boundaryAt x (M.trace z) = N.boundaryAt x (N.trace (T z)) := by
    rw [M.boundaryAt_trace,N.boundaryAt_trace,M.atRim_apply,N.atRim_apply]
    exact hT z (mem_disk.mpr x.2.le)
  apply relation_iso M.boundaryAt N.boundaryAt
  · intro a
    obtain ⟨z,rfl⟩ := M.trace_onto a
    exact ⟨_,ht z,fun b hb => N.boundary_ext fun x => (hb x).symm.trans (ht z x)⟩
  intro b
  obtain ⟨w,rfl⟩ := N.trace_onto b
  obtain ⟨z,rfl⟩ := T.surjective w
  exact ⟨_,ht z,fun a ha => M.boundary_ext fun x => (ha x).trans (ht z x).symm⟩

/-- Write the isomorphism of Lemma 6.1 in the Hölder norms of the degree problem. -/
theorem LinearizedIso.on_models (hi : LinearizedIso R k α m u) (h : Background R k u)
    (M : HolderModel n R α (m+2) ℝ) (N : HolderModel n R α m ℝ)
    (J : HolderModel n R α (m+1) ℝ) (hr : RangeCondition R α) :
    ∃ L : M.Even ≃L[ℝ] N.Even × J.Boundary, ∀ z v, C2 R v → EqOn (M.function z) v (disk n R) →
      EqOn (linearOp (sigmaOperator k u) (CapillaryLp.lift v)) (N.function (L z).1) (disk n R) ∧
        ∀ x : Rim n R, boundaryOp (conormalFactor R) (CapillaryLp.lift v) x = J.boundaryAt x (L z).2 := by
  obtain ⟨L,hL⟩ := hi
  obtain ⟨A,hA⟩ := sameOrder M (diskModel _ _ _ _) hr
  obtain ⟨B,hB⟩ := sameOrder (diskModel _ _ _ _) N hr
  obtain ⟨C,hC⟩ := sameTrace (diskModel _ _ _ _) J hr
  refine ⟨(A.trans L).trans (B.prodCongr C),fun z v hv he => ?_⟩
  obtain ⟨hf,hg⟩ := hL (A z) v hv ((hA z).symm.trans he)
  constructor
  · intro x hx
    have hc := spherical_variation h.high.le (support_cd2 (h.cap.reg _ hx)) (hv _ hx)
    rw [lift_support] at hc
    exact (hc.unique (hf x hx)).trans (hB _ hx)
  intro x
  have hx := mem_disk.mpr x.2.le
  have hc := conormal_variation hr.pos (cd2_diff (support_cd2 (h.cap.reg _ hx))) (hv.diff hx)
  exact (hc.unique (hg x)).trans (hC _ x)

end CapillaryLp.DiskSpace
