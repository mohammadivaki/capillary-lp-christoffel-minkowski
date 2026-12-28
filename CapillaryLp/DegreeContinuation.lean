import CapillaryLp.FrozenOperator
import CapillaryLp.IndexComputation
import CapillaryLp.JetIdentities
import CapillaryLp.CapMain

/-! ## Compactness of the lower order term along the homotopy -/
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

variable {M : HolderModel n R α 4 ℝ} {N : HolderModel n R α 2 ℝ}
    {J : HolderModel n R α 3 ℝ} {k : ℕ} {φ : E n → ℝ} {p q θ c δ C : ℝ}


open Matrix
open scoped Matrix.Norms.Elementwise

namespace Frozen

variable {G : HolderModel n R α 0 ℝ} {D : HolderModel n R α 1 ℝ}
    {d : ℝ} {z z₀ : M.Even} {w₀ w₁ : J.Even} {y₀ y₁ : N.Even}
    {O : Operators M N k}
    {P : J.Even → N.Even →L[ℝ] G.Even × D.Boundary}
    {H : FamilySystem O J p φ} {U : M.Even →L[ℝ] J.Even}

theorem power_compact (H : FamilySystem O J p φ) (hc : 0 < c)
    (hφ : Smooth R φ) (hp : Positive R φ) (he : EvenOn R φ) (C δ : ℝ) :
    IsCompact (closure (H.power '' (Icc 1 p ×ˢ sectionSet H C c δ))) := by
  obtain ⟨L,hL⟩ := M.lowerMap N O.range (by decide)
  obtain ⟨y,hy⟩ := N.of_even O.range.low (regular_smooth O.range.high.le hφ 2) he
  obtain ⟨W,hW⟩ := N.power_exists O.range
  obtain ⟨A,hA⟩ := N.bilinear O.range
  have hy' : Positive R (N.function y) := fun x hx => by rw [hy hx]; exact hp _ hx
  let S := closure (L '' sectionSet H C c δ)
  have hs : IsCompact S := M.lower_compact N O.range (by decide) (S:=sectionSet H C c δ) (B:=C)
    (fun z hz => (Operators.closed_bounds hz.1).1) hL
  have hl (z) (hz : z ∈ S) : Positive R (N.function z) := by
    intro x hx
    let a : disk n R := ⟨x,hx⟩
    have hh : c ≤ 2 * N.atPoint a z := by
      refine closure_minimal (s:=L '' sectionSet H C c δ)
        (t:={z | c ≤ 2 * N.atPoint a z}) ?_
        (isClosed_le continuous_const (continuous_const.mul (N.atPoint a).continuous)) hz
      rintro _ ⟨w,hw,rfl⟩
      change c ≤ 2 * N.atPoint a (L w)
      rw [N.atPoint_apply,hL w hx]
      exact ((Operators.closed_bounds hw.1).2 x hx).1
    rw [N.atPoint_apply] at hh
    change c ≤ 2 * N.function z x at hh
    linarith
  let f (z : ℝ × N.Even) := (z.1-1,z.2)
  let g (z : ℝ × N.Even) := ((z.1 + (k:ℝ) - 1) / (p + k - 1),y)
  let B (z : ℝ × N.Even) := A (W (f z)) (W (g z))
  have hB : ContinuousOn B (Icc 1 p ×ˢ S) := by
    intro t ht
    have hf : Continuous f := (continuous_fst.sub continuous_const).prodMk continuous_snd
    have hg : Continuous g := by unfold g; fun_prop
    have h₁ := (hW.smooth (f t) (hl t.2 ht.2)).continuousAt.comp (f:=f) hf.continuousAt
    have h₂ := (hW.smooth (g t) hy').continuousAt.comp (f:=g) hg.continuousAt
    exact ((A.continuous.continuousAt.comp h₁).clm_apply h₂).continuousWithinAt
  have hk := (isCompact_Icc.prod hs).image_of_continuousOn hB
  refine hk.of_isClosed_subset isClosed_closure (closure_minimal ?_ hk.isClosed)
  rintro _ ⟨⟨q,z⟩,⟨hq,hz⟩,rfl⟩
  have hz' : L z ∈ S := subset_closure ⟨z,hz,rfl⟩
  refine ⟨(q,L z),⟨hq,hz'⟩,N.ext_even O.range.pos fun x hx => ?_⟩
  rw [H.rhs.apply q z (FamilySystem.closed_pos hc hz.1) hx]
  unfold B
  rw [hA _ _ hx]
  simp only [f,g,hW.apply _ _ (hl _ hz') hx,hW.apply _ _ hy' hx,hL z hx,hy hx,psi]


end Frozen

end CapillaryLp.DiskSpace

end

/-! ## The initial linearization as a reference isomorphism -/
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

variable {M : HolderModel n R α 4 ℝ} {N : HolderModel n R α 2 ℝ}
    {J : HolderModel n R α 3 ℝ} {k : ℕ} {φ : E n → ℝ} {p q θ c δ C : ℝ}


open Matrix
open scoped Matrix.Norms.Elementwise

namespace Frozen

variable {G : HolderModel n R α 0 ℝ} {D : HolderModel n R α 1 ℝ}
    {d : ℝ} {z z₀ : M.Even} {w₀ w₁ : J.Even} {y₀ y₁ : N.Even}
    {O : Operators M N k}
    {P : J.Even → N.Even →L[ℝ] G.Even × D.Boundary}
    {H : FamilySystem O J p φ} {U : M.Even →L[ℝ] J.Even}
    {T : Index.Reference M.Even N.Even J.Boundary}

structure Start (H : FamilySystem O J p φ) (z₀ : M.Even) (v : E n → ℝ)
    (T : Index.Reference M.Even N.Even J.Boundary) : Prop where
  smooth : ContDiff ℝ ∞ v
  solves : Solves R k 1 (psi k p φ 1) v
  repr : EqOn (M.function z₀) (support v) (disk n R)
  high : k < n
  lin : ∀ z, T.D z = (H.linearization 1 z₀ z).1
  boundary : T.B = H.boundary

theorem start_exists (H : FamilySystem O J p φ) (hk : 1 ≤ k) (hkn : k < n)
    (hv : ContDiff ℝ ∞ v) (hs : Solves R k 1 (psi k p φ 1) v)
    (he : EvenOn R v) (hz : EqOn (M.function z₀) (support v) (disk n R)) :
    ∃ T, Start H z₀ v T := by
  have hb : Background R k v := ⟨hk,hkn,fun _ _ => hv.contDiffAt,hs.cap,hs.pos,he⟩
  have hi := H.bijective hb hs le_rfl (by exact_mod_cast (show 1 < k+1 by omega)) hz
  have hh : (H.linearization 1 z₀).IsInvertible :=
    ⟨ContinuousLinearEquiv.ofBijective _ (LinearMap.ker_eq_bot.mpr hi.1)
      (LinearMap.range_eq_top.mpr hi.2),rfl⟩
  exact ⟨⟨(fderiv ℝ O.S z₀) - (fderiv ℝ (fun y => H.power (1,y)) z₀),H.boundary,hh⟩,
    hv,hs,hz,hkn,fun _ => rfl,rfl⟩

def interior (H : FamilySystem O J p φ) (a : ℝ × M.Even) := (H.equation a).1

namespace Start

variable (s : Start H z₀ v T)
include s

theorem derivative :
    HasFDerivAt (fun z => interior H (1,z)) T.D z₀ := by
  have hh := (H.has_deriv 1 (FamilySystem.positive s.solves.pos s.repr)).fst
  have he : T.D = ContinuousLinearMap.fst ℝ N.Even J.Boundary ∘L H.linearization 1 z₀ :=
    ContinuousLinearMap.ext s.lin
  rw [he]
  exact hh

theorem affine (h : Restriction O J U) :
    EqOn (J.function (U z₀)) v (disk n R) := by
  simpa only [lift_support] using (h.affine z₀).trans (O.affine_eq s.repr)

theorem value (hu : C2 R u) (he : EqOn (M.function (O.W z)) u (disk n R)) :
    EqOn (N.function (T.D z)) (linearOp (sigmaOperator k v) u) (disk n R) := by
  have hz : EqOn (M.function z) (support u) (disk n R) := by
    intro x hx
    rw [support,← he hx,O.affine z hx,CapillaryLp.lift,mul_div_cancel_left₀ _ (w_pos x).ne']
  have hc : C2 R (support u) := fun x hx => (hu _ hx).div (w_cd2 x) (w_pos x).ne'
  intro x hx
  rw [s.lin]
  simpa only [lift_support,sub_self,shiftedSigma,zero_mul,sub_zero] using
    H.interior_value s.high.le s.solves s.repr hc hz hx

end Start


end Frozen

end CapillaryLp.DiskSpace

end

/-! ## The interior and boundary remainders for the fourth-order problem -/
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

variable {M : HolderModel n R α 4 ℝ} {N : HolderModel n R α 2 ℝ}
    {J : HolderModel n R α 3 ℝ} {k : ℕ} {φ : E n → ℝ} {p q θ c δ C : ℝ}


open Matrix
open scoped Matrix.Norms.Elementwise

namespace Frozen

variable {G : HolderModel n R α 0 ℝ} {D : HolderModel n R α 1 ℝ}
    {d : ℝ} {z z₀ : M.Even} {w₀ w₁ : J.Even} {y₀ y₁ : N.Even}
    {O : Operators M N k}
    {P : J.Even → N.Even →L[ℝ] G.Even × D.Boundary}
    {H : FamilySystem O J p φ} {U : M.Even →L[ℝ] J.Even}
    {T : Index.Reference M.Even N.Even J.Boundary}

def residual (O : Operators M N k) (U : M.Even →L[ℝ] J.Even)
    (P : J.Even → N.Even →L[ℝ] G.Even × D.Boundary)
    (T : Index.Reference M.Even N.Even J.Boundary) (z₀ z : M.Even) :=
  P (U z) (T.D z) - P (U z₀) (O.S z)

theorem residual_value (s : Start H z₀ v T) (h : Restriction O J U) (hs : System J N G D k d P)
    (hu : C4 R u) (hp : Positive R u) (hr : Robin R u)
    (he : EqOn (M.function (O.W z)) u (disk n R))
    (hf : EqOn (N.function (O.S z)) (sigma k u) (disk n R)) :
    EqOn (G.function (residual O U P T z₀ z).1) (interiorError d k v u) (disk n R) ∧
    ∀ x : Rim n R, D.boundaryAt x (residual O U P T z₀ z).2 =
      boundaryTerm R (equationJet n k) (linearJet k v) (field u x) := by
  have ha : C2 R (linearOp (sigmaOperator k v) u) := by
    rw [← linearJet_eval]
    exact fun x hx => ((linearJet_smooth s.smooth k).of_le
      (by simp : (2:WithTop ℕ∞) ≤ ∞)).contDiffAt.comp x (field_reg (hu _ hx))
  have hb : C2 R (sigma k u) := by
    rw [← equationJet_eval]
    exact fun x hx => ((equationJet_smooth n k).of_le
      (by simp : (2:WithTop ℕ∞) ≤ ∞)).contDiffAt.comp x (field_reg (hu _ hx))
  obtain ⟨hl,hl'⟩ := hs.value _ _ _ _ hu.c3.c2 ha hp ((h.affine z).trans he) (s.value hu.c3.c2 he)
  obtain ⟨hm,hm'⟩ := hs.value _ _ _ _ s.solves.cap.reg hb s.solves.pos (s.affine h) hf
  constructor
  · intro x hx
    rw [residual,Prod.fst_sub,← G.atPoint_apply ⟨x,hx⟩,map_sub,G.atPoint_apply,G.atPoint_apply]
    exact congrArg₂ (· - ·) (hl hx) (hm hx)
  intro x
  rw [residual,Prod.snd_sub,map_sub,hl',hm']
  exact boundary_identity O.range.pos hu hr x.2 s.smooth s.solves.cap.robin s.high.le

theorem residual_compact (s : Start H z₀ v T) (h : Restriction O J U) (hs : System J N G D k d P)
    (hc : 0 < c) (C δ : ℝ) :
    IsCompact (closure (residual O U P T z₀ '' sectionSet H C c δ)) := by
  let S := sectionSet H C c δ
  let A (i : S) := residual O U P T z₀ i.val
  choose V hV hp _ hr he hf using fun i : S => affine_rep H hc i.property
  have hu : ∀ i, C4 R (V i) := fun i _ _ => (hV i).contDiffAt
  have hb (i : S) : ‖O.W i.val‖ ≤ ‖O.W.toContinuousLinearMap‖ * C :=
    (O.W.toContinuousLinearMap.le_opNorm _).trans
      (mul_le_mul_of_nonneg_left (Operators.closed_bounds i.property.1).1 (norm_nonneg _))
  have hreg : UniformRegular R α 4 V :=
    (UniformRegular.even_bound M O.range (z:=fun i : S => O.W i.val) hb).congr he
  have hlo (i : S) (x : E n) (hx : x ∈ disk n R) : c/2 ≤ V i x := by
    rw [← he i hx,O.affine i.val hx,CapillaryLp.lift]
    have h₀ := ((Operators.closed_bounds i.property.1).2 x hx).1
    linarith [mul_le_mul_of_nonneg_right (one_le_w x) (show 0 ≤ M.function i.val x by linarith)]
  have hv := fun i => residual_value s h hs (hu i) (hp i) (hr i) (he i) (hf i)
  have hi : UniformRegular R 1 0 (fun i => interiorError d k v (V i)) :=
    interior_uniform O.range.pos hreg hu (half_pos hc) hlo s.smooth s.solves.pos d k
  have hi' := UniformRegular.compact_range
    ((hi.congr (F':=fun i => G.function (A i).1) (fun i => (hv i).1.symm)).even_total
      G O.range (z:=fun i => (A i).1))
  have hh := (uniform_field O.range.pos hreg hu).post
    (boundaryTerm_smooth R (equationJet_smooth n k) (linearJet_smooth s.smooth k))
  have hh' := UniformRegular.compact_range (hh.trace_total D O.range
    (z:=fun i => (A i).2) (fun i => (hv i).2))
  have ht := hi'.prod hh'
  refine ht.of_isClosed_subset isClosed_closure (closure_minimal ?_ ht.isClosed)
  rintro _ ⟨z,hz,rfl⟩
  exact ⟨subset_closure ⟨⟨z,hz⟩,rfl⟩,subset_closure ⟨⟨z,hz⟩,rfl⟩⟩


end Frozen

end CapillaryLp.DiskSpace

end

/-! ## Compactness of the fixed point map on the homogeneous subspace -/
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

variable {M : HolderModel n R α 4 ℝ} {N : HolderModel n R α 2 ℝ}
    {J : HolderModel n R α 3 ℝ} {k : ℕ} {φ : E n → ℝ} {p q θ c δ C : ℝ}


open Matrix
open scoped Matrix.Norms.Elementwise

namespace Frozen

variable {G : HolderModel n R α 0 ℝ} {D : HolderModel n R α 1 ℝ}
    {d : ℝ} {z z₀ : M.Even} {w₀ w₁ : J.Even} {y₀ y₁ : N.Even}
    {O : Operators M N k}
    {P : J.Even → N.Even →L[ℝ] G.Even × D.Boundary}
    {H : FamilySystem O J p φ} {U : M.Even →L[ℝ] J.Even}
    {T : Index.Reference M.Even N.Even J.Boundary}

theorem step_compact (s : Start H z₀ v T) (h : Restriction O J U) (hs : System J N G D k d P)
    (hc : 0 < c) (hδ : 0 < δ) (hf : Smooth R φ) (hp : Positive R φ) (he : EvenOn R φ) (C : ℝ) :
    IsCompact (closure (T.step (interior H) (P (U z₀)) (P ∘ U) ''
      (Icc 1 p ×ˢ sectionSet H C c δ))) := by
  let L := P (U z₀)
  let B := G.Even × D.Boundary
  let f (z : (B →L[ℝ] N.Even) × B × N.Even) := T.solve (z.1 (z.2.1 + L z.2.2))
  have hf' : Continuous f := T.solve.continuous.comp (continuous_fst.clm_apply
    ((continuous_fst.comp continuous_snd).add (L.continuous.comp (continuous_snd.comp continuous_snd))))
  have h₁ := h.inverse_compact (H:=H) (C:=C) hs hc hδ
  have h₂ := residual_compact s h hs hc C δ
  have h₃ := power_compact H hc hf hp he C δ
  have hh := (h₁.prod (h₂.prod h₃)).image hf'
  refine hh.of_isClosed_subset isClosed_closure (closure_minimal ?_ hh.isClosed)
  rintro _ ⟨⟨q,z⟩,⟨hq,hz⟩,rfl⟩
  have hu : U z ∈ closure (U '' sectionSet H C c δ) := subset_closure ⟨z,hz,rfl⟩
  have hi := (h.frozen_data hs hc hδ hu).1
  refine ⟨((P (U z)).inverse,residual O U P T z₀ z,H.power (q,z)),
    ⟨⟨U z,hu,rfl⟩,subset_closure ⟨z,hz,rfl⟩,subset_closure ⟨(q,z),⟨hq,hz⟩,rfl⟩⟩,?_⟩
  change T.solve ((P (U z)).inverse (P (U z) (T.D z) - L (O.S z) + L (H.power (q,z)))) =
    T.solve (T.D z - (P (U z)).inverse (L (O.S z - H.power (q,z))))
  simp only [map_add,map_sub,hi.inverse_apply_self]
  abel

private theorem continuous_step {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {T : Index.Reference X Y Z} {F : ℝ × X → Y} {L : X → Y →L[ℝ] V}
    {B : Y →L[ℝ] V} {x : X} (hf : ContinuousAt F (q,x))
    (hl : ContinuousAt (fun x => (L x).inverse) x) :
    ContinuousAt (T.step F B L) (q,x) := by
  have hh : ContinuousAt (fun a : ℝ × X => T.D a.2) (q,x) :=
    T.D.continuous.continuousAt.comp (f:=Prod.snd) continuousAt_snd
  have hb : ContinuousAt (fun a => B (F a)) (q,x) := B.continuous.continuousAt.comp hf
  have hc : ContinuousAt (fun a : ℝ × X => (L a.2).inverse) (q,x) :=
    ContinuousAt.comp (g:=fun t : X => (L t).inverse) (f:=Prod.snd) (x:=(q,x)) hl continuousAt_snd
  exact T.solve.continuous.continuousAt.comp (hh.sub (hc.clm_apply hb))

theorem frozen_problem (s : Start H z₀ v T) (h : Restriction O J U) (hs : System J N G D k d P)
    (hc : 0 < c) (hδ : 0 < δ) (hf : Smooth R φ) (hp : Positive R φ) (he : EvenOn R φ)
    (hz : z₀ ∈ O.domain C c δ) (hz' : H.equation (1,z₀) = 0) :
    T.Frozen (O.domain C c δ) p z₀ (interior H) (P (U z₀)) (P ∘ U) := by
  have heq : T.equation (interior H) = H.equation := by
    funext a
    rw [Index.Reference.equation,s.boundary]
    rfl
  have ht : T.sectionSet (O.domain C c δ) = sectionSet H C c δ := by
    rw [Index.Reference.sectionSet,s.boundary]
    rfl
  have hl (z) (hm : z ∈ T.sectionSet (O.domain C c δ)) :
      ((P ∘ U) z).IsInvertible ∧ ContinuousAt (P ∘ U) z := by
    rw [ht] at hm
    obtain ⟨hi,hp'⟩ := h.frozen_data hs hc hδ (subset_closure (mem_image_of_mem U hm))
    exact ⟨hi,hp'.comp U.continuous.continuousAt⟩
  have hb : T.B z₀ = 0 := by rw [s.boundary]; exact congrArg Prod.snd hz'
  refine ⟨O.domain_open,hz,by rw [heq]; exact hz',s.derivative,rfl,
    (hl _ ⟨subset_closure hz,hb⟩).2,fun z hm => (hl z hm).1,?_,?_⟩
  · rintro ⟨q,z⟩ ⟨_,hm⟩
    obtain ⟨hi,hp'⟩ := hl _ hm
    have hu : ContinuousAt (fun z => ((P ∘ U) z).inverse) z :=
      (hi.contDiffAt_map_inverse (n:=0)).continuousAt.comp hp'
    have hF : ContinuousAt (interior H) (q,z) := (H.closed_smooth hc hm.1 q).continuousAt.fst
    exact (continuous_step (T:=T) (B:=P (U z₀)) (L:=P ∘ U) hF hu).continuousWithinAt
  rw [ht]
  exact step_compact s h hs hc hδ hf hp he C


end Frozen

end CapillaryLp.DiskSpace

end

/-! ## The Leray–Schauder index with the initial linearization as reference -/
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

variable {M : HolderModel n R α 4 ℝ} {N : HolderModel n R α 2 ℝ}
    {J : HolderModel n R α 3 ℝ} {k : ℕ} {φ : E n → ℝ} {p q θ c δ C : ℝ}


open Matrix
open scoped Matrix.Norms.Elementwise

namespace Frozen

variable {G : HolderModel n R α 0 ℝ} {D : HolderModel n R α 1 ℝ}
    {d : ℝ} {z z₀ : M.Even} {w₀ w₁ : J.Even} {y₀ y₁ : N.Even}
    {O : Operators M N k}
    {P : J.Even → N.Even →L[ℝ] G.Even × D.Boundary}
    {H : FamilySystem O J p φ} {U : M.Even →L[ℝ] J.Even}
    {T : Index.Reference M.Even N.Even J.Boundary}
variable {M' : HolderModel n (Real.tan θ) α 4 ℝ} {N' : HolderModel n (Real.tan θ) α 2 ℝ}
    {J' : HolderModel n (Real.tan θ) α 3 ℝ} {O' : Operators M' N' k}
    {H' : FamilySystem O' J' p φ} {r : ℝ}

def DegreeOne (H : FamilySystem O J p φ) (r c δ : ℝ) : Prop :=
  ∃ (z₀ : M.Even) (A : ℝ × M.Even → M.Even),
    z₀ ∈ O.domain r c δ ∧ H.equation (1,z₀) = 0 ∧
    Index.Reduction (Icc 1 p) (O.domain r c δ) H.equation A ∧
    HasFDerivAt (fun z => A (1,z)) (0 : M.Even →L[ℝ] M.Even) z₀ ∧
    ∀ q ∈ Icc 1 p, Index.index (O.domain r c δ) A q = 1 ∧
      ∃ z ∈ O.domain r c δ, H.equation (q,z) = 0

/-- Only the initial exponent requires an existence hypothesis. -/
theorem degree_of_initial (H' : FamilySystem O' J' p φ)
    (h : Operators.Margin M' k p φ C c δ) (hr : C < r)
    (hk : 1 ≤ k) (hkn : k < n) (hp : 1 < p) (hpk : p < k+1)
    (hθ : Acute θ) (hφ : Admissible θ k p φ)
    (hv : ContDiff ℝ ∞ v) (he : EvenOn (Real.tan θ) v)
    (hs : Solves (Real.tan θ) k 1 (psi k p φ 1) v) :
    DegreeOne H' r c δ := by
  have hd : Smooth (Real.tan θ) v := fun _ _ => hv.contDiffAt
  have hw := Operators.solution_weak hθ hkn.le hs hd he
  obtain ⟨z₀,heq⟩ := M'.of_even O'.range.low
    (regular_smooth O'.range.high.le (smooth_support hd) 4) hw.parity
  have hz : z₀ ∈ O'.domain r c δ := h.mem hr (left_mem_Icc.mpr hp.le) hw heq
  have hz' : H'.equation (1,z₀) = 0 := (H'.closed_zero h.lower (subset_closure hz)).mpr
    ((Operators.zero_iff hkn.le hw.regular.c3.c2 heq).mpr hw.prescribed)
  obtain ⟨T,ht⟩ := start_exists H' hk hkn hv hs he heq
  obtain ⟨U,hu⟩ := restriction_exists O' J'
  have hk' : (1/2:ℝ) < k := by
    have hh : (1:ℝ) ≤ k := by exact_mod_cast hk
    linarith
  obtain ⟨P,hP⟩ := system_exists J' N' (diskModel _ _ _ 0) (diskModel _ _ _ 1)
    O'.range hk hkn (by norm_num) hk'
  have hf := frozen_problem ht hu hP h.lower h.gap hφ.smooth hφ.pos hφ.even hz hz'
  have hh : T.equation (interior H') = H'.equation := by
    funext a
    rw [Index.Reference.equation,ht.boundary]
    rfl
  have hi : ∀ q ∈ Icc 1 p, ∀ z ∈ closure (O'.domain r c δ),
      T.equation (interior H') (q,z) = 0 → z ∈ O'.domain r c δ := by
    rw [hh]
    exact fun _ hq _ hy hf' => h.interior hr hkn.le hq hy ((H'.closed_zero h.lower hy).mp hf')
  have hun : ∀ z ∈ O'.domain r c δ, T.equation (interior H') (1,z) = 0 → z = z₀ := by
    rw [hh]
    intro z hzm hzf
    obtain ⟨w,hw',hw₁⟩ := Operators.closed_weak h.lower hkn.le (subset_closure hzm)
      ((H'.closed_zero h.lower (subset_closure hzm)).mp hzf)
    have hsol := hw₁.solves hθ hk hkn le_rfl (hφ.power hk hp.le le_rfl)
    have hv' := hsol.unique_even hs hθ.tan_pos hk hkn le_rfl (hp.trans hpk) hw₁.lift_even he
    refine M'.ext_even hθ.tan_pos (hw'.trans (EqOn.trans ?_ heq.symm))
    intro x hx
    exact (congrFun (support_lift w) x).symm.trans (congrArg (· / CapillaryLp.w x) (hv' hx))
  obtain ⟨A,hA,_,hD,hq⟩ := hf.degree hp.le hi hun
  rw [hh] at hA hq
  exact ⟨z₀,A,hz,hz',hA,hD,hq⟩


end Frozen

end CapillaryLp.DiskSpace

end

/-! ## The capillary problem by Leray–Schauder degree -/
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

variable {M : HolderModel n R α 4 ℝ} {N : HolderModel n R α 2 ℝ}
    {J : HolderModel n R α 3 ℝ} {k : ℕ} {φ : E n → ℝ} {p q θ c δ C : ℝ}


open Matrix
open scoped Matrix.Norms.Elementwise

namespace Frozen

variable {G : HolderModel n R α 0 ℝ} {D : HolderModel n R α 1 ℝ}
    {d : ℝ} {z z₀ : M.Even} {w₀ w₁ : J.Even} {y₀ y₁ : N.Even}
    {O : Operators M N k}
    {P : J.Even → N.Even →L[ℝ] G.Even × D.Boundary}
    {H : FamilySystem O J p φ} {U : M.Even →L[ℝ] J.Even}
    {T : Index.Reference M.Even N.Even J.Boundary}
variable {M' : HolderModel n (Real.tan θ) α 4 ℝ} {N' : HolderModel n (Real.tan θ) α 2 ℝ}
    {J' : HolderModel n (Real.tan θ) α 3 ℝ} {O' : Operators M' N' k}
    {H' : FamilySystem O' J' p φ} {r : ℝ}

/-- Continuation from one initial solution. The proof uses the degree on the
full space of even functions of class C^{4,α} with the boundary equation included. -/
theorem continuation (hk : 1 ≤ k) (hkn : k < n) (hp : 1 < p) (hpk : p < k+1)
    (hθ : Acute θ) (hφ : Admissible θ k p φ) (ha : 0 < α) (ha' : α < 1)
    (hv : ContDiff ℝ ∞ v) (he : EvenOn (Real.tan θ) v)
    (hs : Solves (Real.tan θ) k 1 (psi k p φ 1) v)
    (M' : HolderModel n (Real.tan θ) α 4 ℝ) (N' : HolderModel n (Real.tan θ) α 2 ℝ)
    (J' : HolderModel n (Real.tan θ) α 3 ℝ) :
    ∃ (O : Operators M' N' k) (H : FamilySystem O J' p φ) (C c δ : ℝ),
      Operators.Margin M' k p φ C c δ ∧
      ∀ r > C, DegreeOne H r c δ := by
  have hr : RangeCondition (Real.tan θ) α := ⟨hθ.tan_pos,ha,ha'⟩
  obtain ⟨O⟩ := operators_nonempty M' N' k hr
  obtain ⟨H⟩ := family_nonempty O J' hk hkn hφ.smooth hφ.pos hφ.even p
  obtain ⟨C,c,δ,h⟩ := Operators.margin_exists M' hk hkn hp hpk hθ hφ hr
  exact ⟨O,H,C,c,δ,h,fun _ hr' => degree_of_initial H h hr' hk hkn hp hpk hθ hφ hv he hs⟩

end Frozen

theorem section_6_degree (hk : 1 ≤ k) (hkn : k < n) (hp : 1 < p) (hpk : p < k+1)
    (hθ : Acute θ) (hφ : Admissible θ k p φ) (ha : 0 < α) (ha' : α < 1)
    (M' : HolderModel n (Real.tan θ) α 4 ℝ) (N' : HolderModel n (Real.tan θ) α 2 ℝ)
    (J' : HolderModel n (Real.tan θ) α 3 ℝ) :
    ∃ (O : Operators M' N' k) (H : FamilySystem O J' p φ) (C c δ : ℝ),
      Operators.Margin M' k p φ C c δ ∧
      ∀ r > C, Frozen.DegreeOne H r c δ := by
  have h₁ := hφ.power hk hp.le le_rfl
  obtain ⟨v,hv,he,hs⟩ := existence hθ.tan_pos hk hkn le_rfl (hp.trans hpk)
    h₁.smooth h₁.pos h₁.even (h₁.datum hθ)
  exact Frozen.continuation hk hkn hp hpk hθ hφ ha ha' hv he hs M' N' J'

theorem surface_by_degree (hk : 1 ≤ k) (hkn : k < n) (hp : 1 < p) (hpk : p < k+1)
    (hθ : Acute θ) (hφ : Admissible θ k p φ) : ∃! Γ, SurfaceSolution θ k p φ Γ := by
  obtain ⟨O,H,C,c,δ,h,hf⟩ := section_6_degree hk hkn hp hpk hθ hφ
    (by norm_num : (0:ℝ≥0) < 1/2) (by norm_num) (diskModel _ _ _ 4)
      (diskModel _ _ _ 2) (diskModel _ _ _ 3)
  obtain ⟨_,_,_,_,_,_,hd⟩ := hf _ (lt_add_one C)
  obtain ⟨z,hz,hz'⟩ := (hd p (right_mem_Icc.mpr hp.le)).2
  have hz₀ := subset_closure hz
  have heq := (H.closed_zero h.lower hz₀).mp hz'
  rw [psi_end hk hp.le] at heq
  obtain ⟨s,_,hw⟩ := Operators.closed_weak h.lower hkn.le hz₀ heq
  obtain ⟨u,hs,he,hu,_⟩ := hw.smooth_rep hθ hk hkn hp.le hpk hφ
  have hc := hs.surface_solution hθ (by omega) hkn.le hu he
  exact ⟨_,hc,fun _ h' => h'.unique_even hc hθ hk hkn hp.le hpk⟩

end CapillaryLp.DiskSpace

namespace CapillaryLp

open Wide

/-- A second proof of Theorem 1.1, by degree along the family of Section 6. -/
theorem theorem_1_1_by_degree {n k : ℕ} {p θ : ℝ} {Φ : E (n+1) → ℝ}
    (hk : 1 ≤ k) (hkn : k < n) (hp : 1 < p) (hpk : p < k+1)
    (h₀ : 0 < θ) (hπ : θ < Real.pi/2)
    (hΦ : AdmissibleOnCap θ k p Φ) : ∃! Γ, OnCap θ k p Φ Γ := by
  have hθ : Acute θ := ⟨h₀,hπ⟩
  obtain ⟨φ,hφ,he⟩ := hΦ.extend hθ
  obtain ⟨Γ,hΓ,hu⟩ := DiskSpace.surface_by_degree hk hkn hp hpk hθ hφ
  exact ⟨Γ,(onCap_iff hθ he).mpr hΓ,fun Λ hΛ => hu Λ ((onCap_iff hθ he).mp hΛ)⟩

end CapillaryLp

end
