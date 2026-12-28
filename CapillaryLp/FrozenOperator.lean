import CapillaryLp.ClosedInclusion
import CapillaryLp.BoundaryLift
import CapillaryLp.PowerEquation
import CapillaryLp.WeakIso

/-! ## Common bounds for families of functions of finite regularity -/
noncomputable section

open Set Metric Filter Topology TauCeti
open scoped NNReal RealInnerProductSpace ContDiff

namespace CapillaryLp.DiskSpace

variable {ι : Type} {n : ℕ} {R : ℝ} {α : ℝ≥0} {x y : E n}
    {X Y Z : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {f f' : E n → X} {g : E n → Y} {D : E n → E n →L[ℝ] X} {m j : ℕ}
    {u v : E n → ℝ} {a b : E n}


variable {F F' : ι → E n → X} {G : ι → E n → Y}
    {L : ι → E n → E n →L[ℝ] X}

def UniformRegular {n : ℕ} (R : ℝ) (α : ℝ≥0) : ℕ → {X : Type} → [NormedAddCommGroup X] →
    [NormedSpace ℝ X] → (ι → E n → X) → Prop
  | 0, _, _, _, F => Uniform α F (disk n R)
  | m+1, X, _, _, F => Uniform α F (disk n R) ∧ ∃ L : ι → E n → E n →L[ℝ] X,
      UniformRegular R α m L ∧ ∀ i, ∀ x ∈ disk n R, HasFDerivWithinAt (F i) (L i x) (disk n R) x

namespace UniformRegular

theorem uniform (h : UniformRegular R α m F) : Uniform α F (disk n R) := by
  cases m with
  | zero => exact h
  | succ => exact h.1

theorem regular (h : UniformRegular R α m F) (i : ι) : Regular R α m (F i) := by
  have hh : Holds α (F i) (disk n R) := by
    obtain ⟨K,hK⟩ := h.uniform.holder
    exact ⟨K,hK i⟩
  induction m generalizing X with
  | zero => exact hh
  | succ m ih =>
    obtain ⟨_,L,hL,hd⟩ := h
    obtain ⟨K,hK⟩ := hL.uniform.holder
    exact ⟨hh,L i,ih hL ⟨K,hK i⟩,hd i⟩

theorem congr (h : UniformRegular R α m F) (he : ∀ i, EqOn (F i) (F' i) (disk n R)) :
    UniformRegular R α m F' := by
  cases m with
  | zero => exact h.uniform.congr he
  | succ m =>
    obtain ⟨hh,L,hL,hd⟩ := h
    exact ⟨hh.congr he,L,hL,fun i x hx => (hd i x hx).congr (he i).symm ((he i).symm hx)⟩

theorem down (h : UniformRegular R α (m+1) F) : UniformRegular R α m F := by
  induction m generalizing X with
  | zero => exact h.1
  | succ m ih =>
    obtain ⟨hf,L,hL,hd⟩ := h
    exact ⟨hf,L,ih hL,hd⟩

theorem of_le (h : UniformRegular R α m F) (hj : j ≤ m) : UniformRegular R α j F := by
  induction hj with
  | refl => exact h
  | step _ ih => exact ih h.down

theorem derivative (h : UniformRegular R α (m+1) F) (hR : 0 < R)
    (hd : ∀ i, ∀ x ∈ disk n R, HasFDerivWithinAt (F i) (L i x) (disk n R) x) :
    UniformRegular R α m L := by
  obtain ⟨_,D,hD,hf⟩ := h
  exact hD.congr (fun i _ hx => (disk_unique n hR _ hx).eq (hf i _ hx) (hd i _ hx))

theorem diff (h : UniformRegular R α (m+1) F) (hR : 0 < R)
    (hd : ∀ i, ∀ x ∈ disk n R, DifferentiableAt ℝ (F i) x) :
    UniformRegular R α m (fun i => fderiv ℝ (F i)) :=
  h.derivative hR (fun i _ hx => (hd i _ hx).hasFDerivAt.hasFDerivWithinAt)

theorem lip_base (h : UniformRegular R α (m+1) F) : Uniform 1 F (disk n R) := by
  obtain ⟨hF,L,hL,hd⟩ := h
  obtain ⟨_,M,hM⟩ := hF
  obtain ⟨_,K,hK⟩ := hL.uniform
  have hu : Uniform 1 F (disk n R) := ⟨K,M,fun i => ⟨((disk_convex _ _).lipschitzOnWith_of_nnNorm_hasFDerivWithin_le
    (hd i) (fun _ hx => NNReal.coe_le_coe.mp ((hK i).2 _ hx))).holderOnWith,(hM i).2⟩⟩
  exact hu

theorem lip (h : UniformRegular R α (m+1) F) : UniformRegular R 1 m F := by
  induction m generalizing X with
  | zero => exact h.lip_base
  | succ m ih =>
    have hu := h.lip_base
    obtain ⟨_,L,hL,hd⟩ := h
    exact ⟨hu,L,ih hL,hd⟩

end UniformRegular

end CapillaryLp.DiskSpace

end

/-! ## The chain rule for uniform bounds of finite order -/
noncomputable section

open Set Metric Filter Topology TauCeti
open scoped NNReal RealInnerProductSpace ContDiff

namespace CapillaryLp.DiskSpace

variable {ι : Type} {n : ℕ} {R : ℝ} {α : ℝ≥0} {x y : E n}
    {X Y Z : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {f f' : E n → X} {g : E n → Y} {D : E n → E n →L[ℝ] X} {m j : ℕ}
    {u v : E n → ℝ} {a b : E n}


variable {F F' : ι → E n → X} {G : ι → E n → Y}
    {L : ι → E n → E n →L[ℝ] X}

namespace UniformRegular

variable [FiniteDimensional ℝ X] [FiniteDimensional ℝ Y]

theorem linear (h : UniformRegular R α m F) (A : X →L[ℝ] Y) :
    UniformRegular R α m (fun i x => A (F i x)) := by
  induction m generalizing X Y with
  | zero =>
    let _ := FiniteDimensional.proper ℝ X
    exact h.uniform.post (A.contDiff)
  | succ m ih =>
    let _ := FiniteDimensional.proper ℝ X
    obtain ⟨hb,L,hL,hd⟩ := h
    exact ⟨hb.post A.contDiff,_,ih hL (ContinuousLinearMap.compL ℝ (E n) X Y A),
      fun i x hx => A.hasFDerivAt.comp_hasFDerivWithinAt x (hd i _ hx)⟩

theorem prod (h : UniformRegular R α m F) (hg : UniformRegular R α m G) :
    UniformRegular R α m (fun i x => (F i x,G i x)) := by
  induction m generalizing X Y with
  | zero => exact h.uniform.prod hg.uniform
  | succ m ih =>
    obtain ⟨hb,L,hL,hd⟩ := h
    obtain ⟨hc,P,hP,he⟩ := hg
    refine ⟨hb.prod hc,fun i x => (L i x).prod (P i x),?_,fun i _ hx => (hd i _ hx).prodMk (he i _ hx)⟩
    exact (ih hL hP).linear
      (ContinuousLinearMap.prodₗᵢ (𝕜:=ℝ) (E:=E n) (F:=X) (G:=Y) ℝ).toContinuousLinearEquiv.toContinuousLinearMap

theorem post (h : UniformRegular R α m F) {P : X → Y} (hp : ContDiff ℝ ∞ P) :
    UniformRegular R α m (fun i x => P (F i x)) := by
  induction m generalizing X Y with
  | zero =>
    let _ := FiniteDimensional.proper ℝ X
    exact h.uniform.post (hp.of_le (by simp))
  | succ m ih =>
    let _ := FiniteDimensional.proper ℝ X
    have hb := h.uniform.post (hp.of_le (by simp))
    have hc := h.down
    obtain ⟨_,L,hL,hd⟩ := h
    have hg := ih (hc.prod hL) (P:=fun z => (fderiv ℝ P z.1).comp z.2)
      (((hp.fderiv_right (m:=∞) (by simp)).comp contDiff_fst).clm_comp contDiff_snd)
    exact ⟨hb,_,hg,fun i x hx => ((hp.differentiable (by simp)) _).hasFDerivAt.comp_hasFDerivWithinAt
      x (hd i _ hx)⟩

omit [FiniteDimensional ℝ X] in
theorem fixed (h : Regular R α m f) (ha : 0 < α) : UniformRegular R α m (fun _ : ι => f) := by
  induction m generalizing X with
  | zero => exact h.holds.uniform ha (disk_compact _ _)
  | succ m ih =>
    obtain ⟨hb,D,hD,hd⟩ := h
    exact ⟨hb.uniform ha (disk_compact _ _),_,ih hD,fun _ => hd⟩

omit [FiniteDimensional ℝ X] in
theorem smooth (hf : Smooth R f) (m : ℕ) : UniformRegular R 1 m (fun _ : ι => f) :=
  fixed (regular_smooth le_rfl hf m) one_pos

end UniformRegular

end CapillaryLp.DiskSpace

end

/-! ## Bounds for the iterated Banach space construction -/
noncomputable section

open Set Metric Filter Topology TauCeti
open scoped NNReal RealInnerProductSpace ContDiff

namespace CapillaryLp.DiskSpace

variable {ι : Type} {n : ℕ} {R : ℝ} {α : ℝ≥0} {x y : E n}
    {X Y Z : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {f f' : E n → X} {g : E n → Y} {D : E n → E n →L[ℝ] X} {m j : ℕ}
    {u v : E n → ℝ} {a b : E n}


variable {F F' : ι → E n → X} {G : ι → E n → Y}
    {L : ι → E n → E n →L[ℝ] X}

namespace UniformRegular

open HolderModel

theorem holder_bound {z : ι → H n R α X} {B : ℝ} (hb : ∀ i, ‖z i‖ ≤ B) :
    Uniform α (fun i => raw (z i)) (disk n R) := by
  refine ⟨B.toNNReal,B.toNNReal,fun i => ⟨?_,fun x hx => ?_⟩⟩
  · exact (raw_holder (z i)).mono_const (NNReal.coe_le_coe.mp
      ((hb i).trans (Real.le_coe_toNNReal _)))
  exact (raw_bound _ hx).trans ((hb i).trans (Real.le_coe_toNNReal _))

theorem build_bound [CompleteSpace X] {B : ℝ} {z : ι → (build n R α m X).Carrier}
    (hb : ∀ i, ‖z i‖ ≤ B) :
    UniformRegular R α m (fun i => raw ((build n R α m X).store (z i))) := by
  induction m generalizing X with
  | zero => exact holder_bound hb
  | succ m ih =>
    let N := build n R α m (E n →L[ℝ] X)
    change ι → ↥N.compatible at z
    have hh (i : ι) : ‖(z i).val.1‖ ≤ B ∧ ‖(z i).val.2‖ ≤ B := by
      exact max_le_iff.mp ((Prod.norm_def (z i).val) ▸ (show ‖(z i).val‖ ≤ B from hb i))
    exact ⟨holder_bound (z:=fun i => (z i).val.1) (fun i => (hh i).1),_,
      ih (z:=fun i => (z i).val.2) (fun i => (hh i).2),fun i => (z i).property⟩

theorem even_bound (M : HolderModel n R α m ℝ) (hr : RangeCondition R α)
    {z : ι → M.Even} {B : ℝ} (hb : ∀ i, ‖z i‖ ≤ B) :
    UniformRegular R α m (fun i => M.function (z i)) := by
  obtain ⟨D,hD⟩ := M.lowerMap (build n R α m ℝ) hr le_rfl
  have hh (i : ι) : ‖(D (z i)).val‖ ≤ ‖D‖ * B :=
    (D.le_opNorm _).trans (mul_le_mul_of_nonneg_left (hb i) (norm_nonneg _))
  exact (build_bound hh).congr (fun i => hD _)

end UniformRegular

end CapillaryLp.DiskSpace

end

/-! ## Compactness after the loss of one derivative -/
noncomputable section

open Set Metric Filter Topology TauCeti
open scoped NNReal RealInnerProductSpace ContDiff

namespace CapillaryLp.DiskSpace

variable {ι : Type} {n : ℕ} {R : ℝ} {α : ℝ≥0} {x y : E n}
    {X Y Z : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {f f' : E n → X} {g : E n → Y} {D : E n → E n →L[ℝ] X} {m j : ℕ}
    {u v : E n → ℝ} {a b : E n}


variable {F F' : ι → E n → X} {G : ι → E n → Y}
    {L : ι → E n → E n →L[ℝ] X}

namespace UniformRegular

open HolderModel

theorem holder_total [FiniteDimensional ℝ X] (ha : α < 1) {z : ι → H n R α X}
    (hu : Uniform 1 (fun i => raw (z i)) (disk n R)) :
    TotallyBounded (range z) := by
  let _ := FiniteDimensional.proper ℝ X
  obtain ⟨K,M,h⟩ := hu
  let P (i : ι) := pack 1 ((h i).1.continuousOn one_pos) (h i).1
  have hc := (HolderSpace.isCompactOperator_inclusionL (X:=disk n R) (Y:=X)
    ha).isCompact_closure_image_closedBall ((M:ℝ)+K)
  apply hc.totallyBounded.subset
  rintro _ ⟨i,rfl⟩
  refine subset_closure ⟨P i,mem_closedBall_zero_iff.mpr (pack_bound _ _ M.coe_nonneg (h i).2),?_⟩
  exact HolderSpace.ext (fun x => raw_coe _ x)

omit [NormedSpace ℝ X] in
theorem compact_range [CompleteSpace X] {z : ι → X} (h : TotallyBounded (range z)) :
    IsCompact (closure (range z)) :=
  isCompact_iff_totallyBounded_isComplete.mpr ⟨h.closure,isClosed_closure.isComplete⟩

theorem build_total [CompleteSpace X] [FiniteDimensional ℝ X] (hr : RangeCondition R α)
    {z : ι → (build n R α m X).Carrier}
    (hu : UniformRegular R 1 m (fun i => raw ((build n R α m X).store (z i)))) :
    TotallyBounded (range z) := by
  induction m generalizing X with
  | zero => exact holder_total hr.high (z:=z) hu
  | succ m ih =>
    let N := build n R α m (E n →L[ℝ] X)
    change ι → ↥N.compatible at z
    have hc := compact_range (holder_total hr.high (z:=fun i => (z i).val.1) hu.uniform)
    have hd := compact_range (ih (z:=fun i => (z i).val.2)
      (hu.derivative hr.pos (L:=fun i => raw (N.store (z i).val.2)) (fun i => (z i).property)))
    apply (totallyBounded_image_iff (isUniformInducing_val (N.compatible : Set (H n R α X × N.Carrier)))).mp
    apply (hc.prod hd).totallyBounded.subset
    rintro _ ⟨_,⟨i,rfl⟩,rfl⟩
    exact ⟨subset_closure ⟨i,rfl⟩,subset_closure ⟨i,rfl⟩⟩

theorem even_total (M : HolderModel n R α m ℝ) (hr : RangeCondition R α)
    {z : ι → M.Even} (hu : UniformRegular R 1 m (fun i => M.function (z i))) :
    TotallyBounded (range z) := by
  let N := build n R α m ℝ
  obtain ⟨D,hD⟩ := M.lowerMap N hr le_rfl
  obtain ⟨B,hB⟩ := N.lowerMap M hr le_rfl
  have ht := build_total hr (m:=m) (X:=ℝ) (z:=fun i => (D (z i)).val)
    (hu.congr fun i => (hD _).symm)
  have hc : TotallyBounded (range (D ∘ z)) := by
    apply (totallyBounded_image_iff (isUniformInducing_val (N.evenSpace : Set N.Carrier))).mp
    exact ht.subset (by rintro _ ⟨_,⟨i,rfl⟩,rfl⟩; exact ⟨i,rfl⟩)
  apply (hc.image B.uniformContinuous).subset
  rintro _ ⟨i,rfl⟩
  exact ⟨D (z i),⟨i,rfl⟩,M.ext_even hr.pos ((hB _).trans (hD _))⟩

end UniformRegular

end CapillaryLp.DiskSpace

end

/-! ## The compact embedding and the restriction to the boundary -/
noncomputable section

open Set Metric Filter Topology TauCeti
open scoped NNReal RealInnerProductSpace ContDiff

namespace CapillaryLp.DiskSpace

variable {ι : Type} {n : ℕ} {R : ℝ} {α : ℝ≥0} {x y : E n}
    {X Y Z : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {f f' : E n → X} {g : E n → Y} {D : E n → E n →L[ℝ] X} {m j : ℕ}
    {u v : E n → ℝ} {a b : E n}


variable {F F' : ι → E n → X} {G : ι → E n → Y}
    {L : ι → E n → E n →L[ℝ] X}

open HolderModel

theorem HolderModel.lower_compact (M : HolderModel n R α m ℝ) (N : HolderModel n R α j ℝ)
    (hr : RangeCondition R α) (h : j < m) {S : Set M.Even} {B : ℝ} (hb : ∀ z ∈ S, ‖z‖ ≤ B)
    {D : M.Even →L[ℝ] N.Even} (he : ∀ z, EqOn (N.function (D z)) (M.function z) (disk n R)) :
    IsCompact (closure (D '' S)) := by
  have hh := UniformRegular.even_bound M hr (z:=fun z : S => z.val) (fun z => hb _ z.2)
  have hc := (((hh.of_le h).lip).congr (F':=fun i : S => N.function (D i.val))
    (fun i => (he _).symm)).even_total N hr (z:=fun i : S => D i.val)
  rw [← image_eq_range] at hc
  exact isCompact_iff_totallyBounded_isComplete.mpr ⟨hc.closure,isClosed_closure.isComplete⟩

theorem Regular.of_lip (h : Regular R 1 m f) (ha : α ≤ 1) : Regular R α m f := by
  have hh : Holds α f (disk n R) := by
    obtain ⟨K,hK⟩ := h.holds
    obtain ⟨B,hB⟩ := (disk_compact _ _).exists_bound_of_continuousOn (h.cont one_pos)
    exact ⟨_,((holderOnWith_one.mp hK)).holderOnWith_of_norm_le
      (M:=B.toNNReal) (fun x hx => (hB _ hx).trans (Real.le_coe_toNNReal _)) ha⟩
  induction m generalizing X with
  | zero => exact hh
  | succ m ih =>
    obtain ⟨_,D,hD,hd⟩ := h
    obtain ⟨K,hK⟩ := hD.holds
    obtain ⟨B,hB⟩ := (disk_compact _ _).exists_bound_of_continuousOn (hD.cont one_pos)
    exact ⟨hh,D,ih hD ⟨_,(holderOnWith_one.mp hK).holderOnWith_of_norm_le
      (M:=B.toNNReal) (fun x hx => (hB _ hx).trans (Real.le_coe_toNNReal _)) ha⟩,hd⟩

namespace UniformRegular

theorem negative [FiniteDimensional ℝ X] (h : UniformRegular R α m F) :
    UniformRegular R α m (fun i x => F i (-x)) := by
  have hl : LipschitzOnWith 1 (fun x : E n => -x) (disk n R) :=
    (isometry_neg (G:=E n)).lipschitzWith.lipschitzOnWith
  have hm : MapsTo (fun x : E n => -x) (disk n R) (disk n R) := fun _ hx => by simpa using hx
  induction m generalizing X with
  | zero => exact h.uniform.pre hl hm
  | succ m ih =>
    obtain ⟨hh,L,hL,hd⟩ := h
    let A : E n →L[ℝ] E n := -ContinuousLinearMap.id ℝ _
    have ht (x : E n) : HasFDerivWithinAt (fun x : E n => -x) A (disk n R) x :=
      (hasFDerivAt_id x).neg.hasFDerivWithinAt
    refine ⟨hh.pre hl hm,_,(ih hL).linear ((ContinuousLinearMap.compL ℝ (E n) (E n) X).flip A),?_⟩
    exact fun i x hx => (hd i _ (hm hx)).comp x (ht x) hm

theorem symmetric {V : ι → E n → ℝ} (h : UniformRegular R α m V) :
    UniformRegular R α m (fun i => evenPart (V i)) :=
  (h.prod h.negative).post (P:=fun z => (1/2:ℝ) * (z.1+z.2)) (by fun_prop)

end UniformRegular

end CapillaryLp.DiskSpace

end

/-! ## Relative compactness of uniformly bounded traces -/
noncomputable section

open Set Metric Filter Topology TauCeti
open scoped NNReal RealInnerProductSpace ContDiff

namespace CapillaryLp.DiskSpace

variable {ι : Type} {n : ℕ} {R : ℝ} {α : ℝ≥0} {x y : E n}
    {X Y Z : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {f f' : E n → X} {g : E n → Y} {D : E n → E n →L[ℝ] X} {m j : ℕ}
    {u v : E n → ℝ} {a b : E n}


variable {F F' : ι → E n → X} {G : ι → E n → Y}
    {L : ι → E n → E n →L[ℝ] X}

namespace UniformRegular

open HolderModel

theorem trace_total (M : HolderModel n R α m ℝ) (hr : RangeCondition R α)
    {z : ι → M.Boundary} {V : ι → E n → ℝ} (h : UniformRegular R 1 m V)
    (he : ∀ i, ∀ x : Rim n R, M.boundaryAt x (z i) = V i x) : TotallyBounded (range z) := by
  have hh := h.symmetric
  have hf (i : ι) : EvenOn R (evenPart (V i)) := fun x _ => by simp [evenPart,add_comm]
  choose y hy using fun i => M.of_even hr.low ((hh.regular i).of_lip hr.high.le) (hf i)
  have hc := (hh.congr (F':=fun i => M.function (y i)) (fun i => (hy i).symm)).even_total
    M hr (z:=y)
  apply (hc.image M.trace.uniformContinuous).subset
  rintro _ ⟨i,rfl⟩
  refine ⟨y i,⟨i,rfl⟩,M.boundary_ext fun x => ?_⟩
  obtain ⟨w,hw⟩ := M.trace_onto (z i)
  let x' : Rim n R := ⟨-x.val,by rw [norm_neg,x.property]⟩
  have h₀ (b : Rim n R) : M.function w b = V i b := by
    rw [← M.atRim_apply,← M.boundaryAt_trace,hw,he]
  have hx := mem_disk.mpr x.2.le
  have h' : V i (-x.val) = V i x.val := (h₀ x').symm.trans ((M.parity w x hx).trans (h₀ x))
  rw [M.boundaryAt_trace,M.atRim_apply,hy i hx,evenPart,h',he]
  ring

end UniformRegular

end CapillaryLp.DiskSpace

end

/-! ## The shifted linear operator on the second-order Hölder space -/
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

structure Scalar (N : HolderModel n R α 2 ℝ) (G : HolderModel n R α 0 ℝ)
    (k : ℕ) (d : ℝ) (A : N.Even → N.Even →L[ℝ] G.Even) : Prop where
  cont : ∀ y, Positive R (N.function y) → ContinuousAt A y
  value : ∀ y v₀ u v, C2 R u → C2 R v → Positive R u →
    EqOn (N.function y) u (disk n R) → EqOn (N.function v₀) v (disk n R) →
    EqOn (G.function (A y v₀)) (shiftedSigma k d u v) (disk n R)

theorem scalar_principal {S : N.Even → G.Even} (hR : 0 < R) (hkn : k ≤ n)
    (hs : ContDiff ℝ ∞ S)
    (hS : ∀ y, EqOn (G.function (S y)) (fun x => jetValue k x (matrixField N y x)) (disk n R))
    (hu : C2 R u) (hv : C2 R v)
    (he : EqOn (N.function y₀) u (disk n R)) (he' : EqOn (N.function y₁) v (disk n R)) :
    EqOn (G.function (fderiv ℝ S y₀ y₁)) (linearOp (sigmaOperator k u) v) (disk n R) := by
  intro x hx
  let g (t : ℝ) := y₀ + t • y₁
  have hg : HasDerivAt g y₁ 0 := affine_deriv _ _
  have hf : HasFDerivAt S (fderiv ℝ S y₀) (g 0) := by
    rw [show g 0 = y₀ by simp [g]]
    exact (hs.differentiable (by simp) _).hasFDerivAt
  have ht := (G.atPoint ⟨x,hx⟩).hasFDerivAt.comp_hasDerivAt 0 (hf.comp_hasDerivAt 0 hg)
  rw [← G.atPoint_apply ⟨x,hx⟩]
  refine ht.unique ((sigma_variation hkn (hu _ hx) (hv _ hx)).congr_of_eventuallyEq ?_)
  filter_upwards with t
  have hc : C2 R (u + t • v) := fun _ hy => (hu _ hy).add ((hv _ hy).const_smul t)
  rw [Function.comp_apply,Function.comp_apply,G.atPoint_apply,hS _ hx]
  dsimp only [g]
  rw [
    matrixField_eq N hR (function_line he he' t) hc hx,jetValue_hess]

theorem unlifted (N : HolderModel n R α 2 ℝ) (G : HolderModel n R α 0 ℝ)
    (hr : RangeCondition R α) (k : ℕ) :
    SmoothField G (fun y x => jetValue k x (matrixField N y x)) := by
  apply (SmoothField.normalized N G hr k).congr
  intro y x _
  dsimp only [jetValue,sigmaFactor]
  rw [det_Hess_w,div_inv_eq_mul]
  ring

end Frozen

end CapillaryLp.DiskSpace

end

/-! ## The unweighted radial Robin map -/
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

def radial (u : E n → ℝ) (x : E n) := fderiv ℝ u x x - u x

theorem radial_map (N : HolderModel n R α 2 ℝ) (D : HolderModel n R α 1 ℝ)
    (hr : RangeCondition R α) :
    ∃ B : N.Even →L[ℝ] D.Even, ∀ y u, C2 R u → EqOn (N.function y) u (disk n R) →
      EqOn (D.function (B y)) (radial u) (disk n R) := by
  let P (p : disk n R) := ContinuousLinearMap.apply ℝ ℝ p.val ∘L N.gradAt p - N.atPoint p
  have he (y : N.Even) (u : E n → ℝ) (hu : C2 R u) (hy : EqOn (N.function y) u (disk n R))
      (p : disk n R) : P p y = radial u p := by
    change N.gradAt p y p - N.atPoint p y = _
    rw [N.gradAt_apply,N.atPoint_apply,N.grad_eq hr.pos (by decide) hy hu p.2,hy p.2,radial]
  have hi : OperatorData (n:=n) R 0 (fun _ => 1) :=
    ⟨fun _ _ => contDiffAt_const,fun _ _ => rfl,fun _ _ => contDiffAt_const,
      fun _ _ => one_pos,fun _ _ => rfl⟩
  have hh (y : N.Even) : ∃! v, ∀ p : disk n R, P p y = D.atPoint p v := by
    obtain ⟨u,hc,hu,hp,hy⟩ := N.representative hr (by decide) y
    obtain ⟨v,hv⟩ := D.of_even hr.low (hi.boundary_reg hr hc hu) (hi.boundary_even hr.pos hc hp)
    have h (p : disk n R) : P p y = D.atPoint p v := by
      rw [he y u hc hy,D.atPoint_apply,hv p.2,boundaryOp,one_mul,radial]
    refine ⟨v,h,fun w hw => D.ext_even hr.pos fun x hx => ?_⟩
    rw [← D.atPoint_apply ⟨x,hx⟩,← D.atPoint_apply ⟨x,hx⟩,← hw,← h]
  obtain ⟨B,hB⟩ := relation_map P D.atPoint hh
  refine ⟨B,fun y u hu hy x hx => ?_⟩
  rw [← D.atPoint_apply ⟨x,hx⟩,← hB,he y u hu hy]

end Frozen

end CapillaryLp.DiskSpace

end

/-! ## The coefficient of the third normal derivative -/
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

/-- The additional term vanishes on the rim and keeps the coefficient positive at the origin. -/
def normalJet (R : ℝ) (k : ℕ) (x : E n) (A : Mat n) :=
  sigmaFactor k x * ((k:ℝ) * slot k A (Hess w x) (CapillaryLp.outer x x)) +
    (R^2 - ⟪x,x⟫)^2

def normal (R : ℝ) (k : ℕ) (u : E n → ℝ) (x : E n) := normalJet R k x (Hess u x)

theorem normal_rim (hkn : k ≤ n) (u : E n → ℝ) (hx : ‖x‖ = R) :
    normal R k u x = sigmaOperator k u x (CapillaryLp.outer x x) := by
  simp [normal,normalJet,sigmaOperator_apply hkn,hx]

theorem normal_pos (hk : 1 ≤ k) (hkn : k < n) (hR : 0 < R)
    (ha : (Hess u x).PosSemidef) (hs : 0 < sigma k u x) : 0 < normal R k u x := by
  by_cases hx : x = 0
  · subst x
    have h : CapillaryLp.outer (0:E n) 0 = 0 := by ext; simp [CapillaryLp.outer]
    simp only [normal,normalJet,h,map_zero,mul_zero,inner_zero_left,sub_zero,zero_add]
    positivity
  have hp := sigmaFactor_pos hkn.le x
  rw [← jetValue_hess,jetValue] at hs
  exact add_pos_of_pos_of_nonneg (mul_pos hp (mul_pos (by positivity)
    (slot_pos_weak hk hkn ha (Hess_w_pos x) (pos_of_mul_pos_right hs hp.le) hx))) (sq_nonneg _)

theorem normal_field (J : HolderModel n R α 3 ℝ) (D : HolderModel n R α 1 ℝ)
    (hr : RangeCondition R α) (hkn : k < n) :
    SmoothField D (fun z x => normalJet R k x (matrixField J z x)) := by
  have hn : 0 < n := (Nat.zero_le k).trans_lt hkn
  have hf : SmoothField D (fun _ : J.Even => sigmaFactor k) :=
    SmoothField.fixed hr (fun _ _ => (sigmaFactor_cd n k).contDiffAt)
      (fun x _ => by simp [sigmaFactor])
  have hg : SmoothField D (fun _ : J.Even => fun x => (R^2-⟪x,x⟫)^2) :=
    SmoothField.fixed hr (fun _ _ => (contDiffAt_const.sub
      (contDiffAt_id.inner ℝ contDiffAt_id)).pow _) (fun x _ => by simp)
  have ho (i j : Fin n) : SmoothField D
      (fun _ : J.Even => fun x => CapillaryLp.outer x x i j) := by
    refine SmoothField.fixed hr ?_ ?_
    · exact fun _ _ => ((EuclideanSpace.proj i : E n →L[ℝ] ℝ).contDiff.mul
        (EuclideanSpace.proj j : E n →L[ℝ] ℝ).contDiff).contDiffAt
    exact fun x _ => by simp [CapillaryLp.outer]
  have hs : SmoothField D (fun z x => slot k (matrixField J z x) (Hess w x) (CapillaryLp.outer x x)) := by
    simp only [slot_apply hn]
    apply SmoothField.discriminant hr
    intro l i j
    by_cases h : l = ⟨0,hn⟩
    · simpa only [h,Function.update_self] using ho i j
    simp only [Function.update_of_ne h]
    by_cases hl : l.val < k
    · simpa only [copies,hl,ite_true] using SmoothField.entry J D hr i j
    simpa only [copies,hl,ite_false] using SmoothField.model_entry (X:=J.Even) D hr i j
  exact (hf.mul ((SmoothField.const hr (k:ℝ)).mul hs hr) hr).add hg

end Frozen

end CapillaryLp.DiskSpace

end

/-! ## Continuous dependence of the shifted equation on the affine support -/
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

set_option maxHeartbeats 450000 in
theorem scalar_exists (N : HolderModel n R α 2 ℝ) (G : HolderModel n R α 0 ℝ)
    (hr : RangeCondition R α) (hkn : k ≤ n) (d : ℝ) :
    ∃ A, Scalar N G k d A := by
  obtain ⟨S,hs,hS⟩ := unlifted N G hr k
  obtain ⟨P,hP⟩ := G.power_exists hr
  obtain ⟨U,hU⟩ := N.lowerMap G hr (by decide)
  obtain ⟨B,hB⟩ := G.bilinear hr
  let c (y : N.Even) := d • B (S y) (P (-1,U y))
  let A (y : N.Even) := fderiv ℝ S y - (B (c y) ∘L U)
  have hl (y : N.Even) (hy : Positive R (N.function y)) : Positive R (G.function (U y)) :=
    fun x hx => by rw [hU _ hx]; exact hy _ hx
  refine ⟨A,?_,?_⟩
  · intro y hy
    have hc : ContinuousAt (fun z => P (-1,U z)) y :=
      (hP.smooth (-1,U y) (hl y hy)).continuousAt.comp (f:=fun z => (-1,U z))
        (continuousAt_const.prodMk U.continuous.continuousAt)
    have hc' : ContinuousAt c y :=
      (continuousAt_const (y:=d)).smul ((B.continuous.comp hs.continuous).continuousAt.clm_apply hc)
    exact (hs.continuous_fderiv (by simp)).continuousAt.sub
      ((B.continuous.continuousAt.comp (f:=c) hc').clm_comp (continuousAt_const (y:=U)))
  intro y v₀ u v hu hv hp he he' x hx
  have hp' : Positive R (N.function y) := fun x hx => (he hx).symm ▸ hp x hx
  change G.function (fderiv ℝ S y v₀ - B (c y) (U v₀)) x = _
  rw [← G.atPoint_apply ⟨x,hx⟩,map_sub,G.atPoint_apply,G.atPoint_apply,
    scalar_principal hr.pos hkn hs hS hu hv he he' hx,hB _ _ hx]
  dsimp only
  rw [hU _ hx,he' hx,
    ← G.atPoint_apply ⟨x,hx⟩ (c y),show c y = d • B (S y) (P (-1,U y)) from rfl,map_smul,smul_eq_mul,G.atPoint_apply]
  simp only [hB _ _ hx,hS _ hx,
    matrixField_eq N hr.pos he hu hx,jetValue_hess,hP.apply _ _ (hl _ hp') hx,
    hU _ hx,he hx,Real.rpow_neg_one,shiftedSigma,div_eq_mul_inv]

end Frozen

end CapillaryLp.DiskSpace

end

/-! ## The shifted equation with a weighted Robin boundary condition -/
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

structure System (J : HolderModel n R α 3 ℝ) (N : HolderModel n R α 2 ℝ)
    (G : HolderModel n R α 0 ℝ) (D : HolderModel n R α 1 ℝ)
    (k : ℕ) (d : ℝ) (P : J.Even → N.Even →L[ℝ] G.Even × D.Boundary) : Prop where
  range : RangeCondition R α
  low : 1 ≤ k
  high : k < n
  lo : 0 < d
  hi : d < k
  cont : ∀ z, Positive R (J.function z) → ContinuousAt P z
  reg : ∀ z u, C2 R u → EqOn (J.function z) u (disk n R) →
    Regular R α 1 (normal R k u) ∧ EvenOn R (normal R k u)
  value : ∀ z y u v, C2 R u → C2 R v → Positive R u →
    EqOn (J.function z) u (disk n R) → EqOn (N.function y) v (disk n R) →
    EqOn (G.function (P z y).1) (shiftedSigma k d u v) (disk n R) ∧
    ∀ x : Rim n R, D.boundaryAt x (P z y).2 = normal R k u x * radial v x

theorem system_exists (J : HolderModel n R α 3 ℝ) (N : HolderModel n R α 2 ℝ)
    (G : HolderModel n R α 0 ℝ) (D : HolderModel n R α 1 ℝ)
    (hr : RangeCondition R α) (hk : 1 ≤ k) (hkn : k < n) (hd : 0 < d) (hd' : d < k) :
    ∃ P, System J N G D k d P := by
  obtain ⟨A,hA⟩ := scalar_exists N G hr hkn.le d
  obtain ⟨U,hU⟩ := J.lowerMap N hr (by decide)
  obtain ⟨B,hB⟩ := radial_map N D hr
  obtain ⟨W,hw,hW⟩ := normal_field J D hr hkn
  obtain ⟨L,hL⟩ := D.bilinear hr
  let Q (z : J.Even) := D.trace ∘L (L (W z) ∘L B)
  have hc : Continuous Q := continuous_const.clm_comp
    ((L.continuous.comp hw.continuous).clm_comp continuous_const)
  have he (z : J.Even) (u : E n → ℝ) (hu : C2 R u) (hz : EqOn (J.function z) u (disk n R)) :
      EqOn (D.function (W z)) (normal R k u) (disk n R) := by
    intro x hx
    simpa only [matrixField_eq J hr.pos hz hu hx,normal] using hW z hx
  refine ⟨fun z => (A (U z)).prod (Q z),hr,hk,hkn,hd,hd',?_,?_,?_⟩
  · intro z hz
    have hu : Positive R (N.function (U z)) := fun x hx => (hU z hx).symm ▸ hz _ hx
    let T := ContinuousLinearMap.prodₗᵢ (𝕜:=ℝ) (E:=N.Even) (F:=G.Even) (G:=D.Boundary) ℝ
    have h₀ : ContinuousAt (fun z => A (U z)) z :=
      (hA.cont _ hu).comp (f:=U) U.continuous.continuousAt
    exact (T.continuous.continuousAt.comp (f:=fun z => (A (U z),Q z)) (h₀.prodMk hc.continuousAt))
  · intro z u hu hz
    refine ⟨(D.function_reg _).congr (he z u hu hz),fun x hx => ?_⟩
    rw [← he z u hu hz (show -x ∈ disk n R by simpa using hx),D.parity _ x hx,he z u hu hz hx]
  intro z y u v hu hv hp hz hy
  refine ⟨hA.value _ _ _ _ hu hv hp ((hU _).trans hz) hy,fun x => ?_⟩
  have hx := mem_disk.mpr x.2.le
  change D.boundaryAt x (D.trace (L (W z) (B y))) = _
  rw [D.boundaryAt_trace,D.atRim_apply]
  simpa only [hB y v hv hy hx,he z u hu hz hx] using hL (W z) (B y) hx

end Frozen

end CapillaryLp.DiskSpace

end

/-! ## The weakly convex coefficients on the positive level set -/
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

structure Eligible (R : ℝ) (α : ℝ≥0) (k : ℕ) (u : E n → ℝ) : Prop where
  smooth : C2 R u
  reg : Regular R α 2 u
  even : EvenOn R u
  robin : Robin R u
  pos : Positive R u
  convex : ∀ x ∈ disk n R, ∀ b, 0 ≤ D2 u x b b
  level : Positive R (sigma k u)

namespace Eligible

theorem psd (h : Eligible R α k u) (hx : x ∈ disk n R) : (Hess u x).PosSemidef := by
  apply psd_form (Matrix.isHermitian_hessianMatrix (h.smooth _ hx))
  intro b
  rw [form_Hess (h.smooth _ hx)]
  exact h.convex _ hx b

theorem input (h : Eligible R α k u) (hr : RangeCondition R α)
    (hkn : k ≤ n) (hd : 0 < d) (hd' : d < k) :
    ∃ U W : Solution n R α, WeakInput k ((d,W),U) ∧ EqOn (lift U) u (disk n R) ∧
      EqOn (lift W) (model R) (disk n R) := by
  obtain ⟨K,hK⟩ := (h.reg.hess hr.pos h.smooth).holds
  obtain ⟨U,hU⟩ := bundle hr.high.le h.smooth h.robin h.even hK
  obtain ⟨W,hW⟩ := exists_model (R:=R) n hr.high.le
  have hw := strict_of_eq hr.pos (model_cap n R) (model_positive n hr.pos) hW
  have hu := lift_c2 hr.pos U
  refine ⟨U,W,⟨?_,?_,hw,hd,hd',?_⟩,hU,hW⟩
  · intro x hx b
    change 0 ≤ D2 (lift U) x b b
    rw [← form_Hess (hu _ hx),disk_Hess_eq hr.pos hu h.smooth hU hx,form_Hess (h.smooth _ hx)]
    exact h.convex _ hx b
  · intro x hx
    change 0 < lift U x
    rw [hU hx]
    exact h.pos _ hx
  intro x hx
  have hs := h.level x hx
  rw [← jetValue_hess,jetValue] at hs
  change 0 < md k (Hess (lift U) x) (Hess (lift W) x)
  rw [disk_Hess_eq hr.pos hu h.smooth hU hx,
    disk_Hess_eq hr.pos hw.cap.reg (model_cap n R).reg hW hx,Hess_model]
  exact pos_of_mul_pos_right hs (sigmaFactor_pos hkn _).le

theorem variation_eq (h : Eligible R α k u) (hr : RangeCondition R α)
    (hkn : k ≤ n) {U W V : Solution n R α} (hw : WeakInput k ((d,W),U))
    (hU : EqOn (lift U) u (disk n R)) (hW : EqOn (lift W) (model R) (disk n R))
    (hv : C2 R v) (hV : EqOn (lift V) v (disk n R)) (hx : x ∈ disk n R) :
    raw (derivative k ((d,W),U) V).val x =
      u x ^ (-d) * (shiftedSigma k d u v x / sigmaFactor k x) := by
  rw [derivative_raw hr.pos hkn hw.pos V hx,shifted_formula hkn u v d R,
    mul_div_cancel_left₀ _ (sigmaFactor_pos hkn _).ne']
  simp only [variation,mixedVariation,mixedHess,hU hx,hV hx,
    disk_Hess_eq hr.pos (lift_c2 hr.pos U) h.smooth hU hx,
    disk_Hess_eq hr.pos (lift_c2 hr.pos V) hv hV hx,
    disk_Hess_eq hr.pos hw.right.cap.reg (model_cap n R).reg hW hx]

end Eligible

end Frozen

end CapillaryLp.DiskSpace

end

/-! ## The shifted Robin inverse for a weakly convex support -/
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

namespace Eligible

theorem kernel (h : Eligible R α k u) (hr : RangeCondition R α)
    (hk : 1 ≤ k) (hkn : k < n) (hd : 0 < d) (hd' : d < k)
    (hv : C2 R v) (hv' : Regular R α 2 v) (he : EvenOn R v) (hb : Robin R v)
    (hf : EqOn (shiftedSigma k d u v) 0 (disk n R)) : EqOn v 0 (disk n R) := by
  obtain ⟨U,W,hw,hU,hW⟩ := h.input hr hkn.le hd hd'
  obtain ⟨K,hK⟩ := (hv'.hess hr.pos hv).holds
  obtain ⟨V,hV⟩ := bundle hr.high.le hv hb he hK
  have hh : derivative k ((d,W),U) V = 0 := by
    refine Subtype.ext (HolderSpace.ext fun x => ?_)
    rw [← raw_coe,h.variation_eq hr hkn.le hw hU hW hv hV x.2,hf x.2]
    simp
  have hz : V = 0 := hw.inj hr.pos hk hkn (hh.trans (map_zero _).symm)
  rw [hz,map_zero] at hV
  exact hV.symm

theorem solve (h : Eligible R α k u) (hr : RangeCondition R α)
    (hk : 1 ≤ k) (hkn : k < n) (hd : 0 < d) (hd' : d < k)
    (hf : Regular R α 0 φ) (he : EvenOn R φ) :
    ∃ v, C2 R v ∧ Regular R α 2 v ∧ EvenOn R v ∧ Robin R v ∧
      EqOn (shiftedSigma k d u v) φ (disk n R) := by
  obtain ⟨U,W,hw,hU,hW⟩ := h.input hr hkn.le hd hd'
  let g (x : E n) := u x ^ (-d) * (φ x / sigmaFactor k x)
  have hc : Regular R α 0 (fun x => u x ^ (-d)) :=
    h.reg.down.down.post hr.low (P:=fun t => t ^ (-d))
      (fun _ hx => contDiffAt_id.rpow_const_of_ne (h.pos _ hx).ne')
  have hg : Regular R α 0 g := hc.mul
    (hf.div (regular_smooth hr.high.le (fun _ _ => (sigmaFactor_cd n k).contDiffAt) _)
      hr.low (fun x _ => (sigmaFactor_pos hkn.le x).ne')) hr.low
  have he' : EvenOn R g := fun x hx => by simp [g,h.even _ hx,he _ hx,sigmaFactor]
  obtain ⟨K,hK⟩ := hg.holds
  obtain ⟨V,hV⟩ := (hw.bijective hr.pos hr.low hr.high hk hkn).2
    (datum α (hg.cont hr.low) hK he')
  refine ⟨lift V,lift_c2 hr.pos _,Regular.of_hess (m:=0) hr.high.le (lift_c2 hr.pos _)
    (D2_holds hr.pos V),lift_even V,lift_robin hr.pos V,?_⟩
  intro x hx
  have hl := h.variation_eq hr hkn.le hw hU hW (lift_c2 hr.pos V) (V:=V) (fun _ _ => rfl) hx
  rw [hV,raw_apply _ hx] at hl
  change u x ^ (-d) * (φ x / sigmaFactor k x) = _ at hl
  have ht := mul_left_cancel₀ (Real.rpow_pos_of_pos (h.pos _ hx) (-d)).ne' hl
  exact (div_left_inj₀ (sigmaFactor_pos hkn.le x).ne').mp ht.symm

end Eligible

end Frozen

end CapillaryLp.DiskSpace

end

/-! ## The inverse for arbitrary boundary data -/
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

namespace System

variable (h : System J N G D k d P)
include h

theorem injective (hu : Eligible R α k u) (he : EqOn (J.function w₀) u (disk n R)) :
    Function.Injective (P w₀) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro y hy
  obtain ⟨v,hv,hv',he',hh⟩ := N.representative h.range (by decide) y
  obtain ⟨hf,hb⟩ := h.value w₀ y u v hu.smooth hv hu.pos he hh
  have hz : EqOn (shiftedSigma k d u v) 0 (disk n R) := by
    rw [hy,Prod.fst_zero] at hf
    simpa [HolderModel.function] using hf.symm
  have hr : Robin R v := by
    intro x hx
    have hi := hb ⟨x,hx⟩
    rw [hy,Prod.snd_zero,map_zero] at hi
    have hx' := mem_disk.mpr hx.le
    have hp := normal_pos h.low h.high h.range.pos (hu.psd hx') (hu.level _ hx')
    exact sub_eq_zero.mp ((mul_eq_zero.mp hi.symm).resolve_left hp.ne')
  have hh' := hu.kernel h.range h.low h.high h.lo h.hi hv hv' he' hr hz
  exact N.ext_even h.range.pos (by simpa [HolderModel.function] using hh.trans hh')

theorem lift_boundary (hu : Eligible R α k u) (he : EqOn (J.function w₀) u (disk n R))
    (b : D.Boundary) : ∃ y, (P w₀ y).2 = b := by
  obtain ⟨f,hf,hf',hb⟩ := D.boundary_rep b
  obtain ⟨hg,hg'⟩ := h.reg w₀ u hu.smooth he
  have hp (x : E n) (hx : x ∈ disk n R) :=
    normal_pos h.low h.high h.range.pos (hu.psd hx) (hu.level _ hx)
  have hc := hf.div hg h.range.low (fun _ hx => (hp _ hx).ne')
  have hd : EvenOn R (fun x => f x / normal R k u x) := fun x hx => by simp only [hf' _ hx,hg' _ hx]
  obtain ⟨v,hv,hv',he',ht⟩ := extend_normal (m:=0) h.range hc hd
  obtain ⟨y,hy⟩ := N.of_even h.range.low hv' he'
  refine ⟨y,D.boundary_ext fun x => ?_⟩
  rw [(h.value _ _ _ _ hu.smooth hv hu.pos he hy).2 x,radial,ht x x.2,
    mul_div_cancel₀ _ (hp _ (mem_disk.mpr x.2.le)).ne',hb]

theorem lift_interior (hu : Eligible R α k u) (he : EqOn (J.function w₀) u (disk n R))
    (g : G.Even) : ∃ y, P w₀ y = (g,0) := by
  obtain ⟨v,hv,hv',he',hb,hf⟩ := hu.solve h.range h.low h.high h.lo h.hi
    (G.function_reg g) (G.parity g)
  obtain ⟨y,hy⟩ := N.of_even h.range.low hv' he'
  obtain ⟨hg,ht⟩ := h.value w₀ y u v hu.smooth hv hu.pos he hy
  refine ⟨y,Prod.ext (G.ext_even h.range.pos (hg.trans hf)) (D.boundary_ext fun x => ?_)⟩
  rw [ht,radial,hb _ x.2,sub_self,mul_zero,Prod.snd,map_zero]

theorem invertible (hu : Eligible R α k u) (he : EqOn (J.function w₀) u (disk n R)) :
    (P w₀).IsInvertible := by
  have hs : Function.Surjective (P w₀) := by
    rintro ⟨g,b⟩
    obtain ⟨y,hy⟩ := h.lift_boundary hu he b
    obtain ⟨z,hz⟩ := h.lift_interior hu he (g - (P w₀ y).1)
    refine ⟨z+y,?_⟩
    rw [map_add,hz]
    exact Prod.ext (sub_add_cancel _ _) ((zero_add _).trans hy)
  exact ⟨ContinuousLinearEquiv.ofBijective _ (LinearMap.ker_eq_bot.mpr (h.injective hu he))
    (LinearMap.range_eq_top.mpr hs),rfl⟩

end System

end Frozen

end CapillaryLp.DiskSpace

end

/-! ## The admissible supports satisfying the homogeneous boundary condition -/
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

def sectionSet (H : FamilySystem O J p φ) (C c δ : ℝ) :=
  closure (O.domain C c δ) ∩ {z | H.boundary z = 0}

theorem affine_rep (H : FamilySystem O J p φ) (hc : 0 < c)
    (hz : z ∈ sectionSet H C c δ) :
    ∃ u, ContDiff ℝ 4 u ∧ Positive R u ∧ EvenOn R u ∧ Robin R u ∧
      EqOn (M.function (O.W z)) u (disk n R) ∧ EqOn (N.function (O.S z)) (sigma k u) (disk n R) := by
  obtain ⟨v,hv,he,_⟩ := (M.function_reg z).extension O.range.pos O.range.low
  have hv' : C2 R v := fun _ _ => (hv.of_le (by norm_num : (2:WithTop ℕ∞) ≤ 4)).contDiffAt
  have hl := O.affine_eq he.symm
  have hb : H.boundary z = 0 := hz.2
  refine ⟨CapillaryLp.lift v,(w_smooth.of_le (by simp)).mul hv,?_,?_,?_,hl,O.symmetric _ _ hv' he.symm⟩
  · intro x hx
    exact (hl hx) ▸ (show 0 < M.function (O.W z) x by
      rw [O.affine z hx]
      exact mul_pos (w_pos _) (FamilySystem.closed_pos hc hz.1 x hx))
  · intro x hx
    rw [← hl (show -x ∈ disk n R by simpa using hx),M.parity _ x hx,hl hx]
  intro x hx
  have hh := H.boundary_value 1 0 hv' he.symm ⟨x,hx⟩
  change J.boundaryAt _ (H.boundary z) = _ at hh
  rw [hb,map_zero,boundaryOp] at hh
  exact sub_eq_zero.mp ((mul_eq_zero.mp hh.symm).resolve_left (div_pos (w_pos _) O.range.pos).ne')

structure Restriction (O : Operators M N k) (J : HolderModel n R α 3 ℝ)
    (U : M.Even →L[ℝ] J.Even) : Prop where
  affine : ∀ z, EqOn (J.function (U z)) (M.function (O.W z)) (disk n R)
  compact : ∀ {p : ℝ} {φ : E n → ℝ} C c δ, ∀ H : FamilySystem O J p φ, IsCompact (closure (U '' sectionSet H C c δ))

theorem restriction_exists (O : Operators M N k) (J : HolderModel n R α 3 ℝ)
    : ∃ U, Restriction O J U := by
  obtain ⟨L,hL⟩ := M.lowerMap J O.range (by decide)
  refine ⟨L ∘L O.W.toContinuousLinearMap,fun z => hL _,fun {_ _} C c δ H => ?_⟩
  have hh (w) (hw : w ∈ O.W '' sectionSet H C c δ) :
      ‖w‖ ≤ ‖O.W.toContinuousLinearMap‖ * C := by
    obtain ⟨z,hz,rfl⟩ := hw
    exact (O.W.toContinuousLinearMap.le_opNorm _).trans
      (mul_le_mul_of_nonneg_left (Operators.closed_bounds hz.1).1 (norm_nonneg _))
  rw [show (L ∘L O.W.toContinuousLinearMap) '' sectionSet H C c δ =
    L '' (O.W '' sectionSet H C c δ) from (image_image L O.W (sectionSet H C c δ)).symm]
  exact M.lower_compact J O.range (by decide) hh hL

end Frozen

end CapillaryLp.DiskSpace

end

/-! ## Closedness of the conditions on the coefficients -/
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

namespace Restriction

variable (h : Restriction O J U)
include h

theorem coefficient_jet (z : M.Even) (x : disk n R) :
    J.atPoint x (U z) = w x.val * M.function z x ∧
    J.secondAt x (U z) = M.second (O.W z) x ∧
    jetValue k x.val (matOf n (J.secondAt x (U z))) = N.function (O.S z) x := by
  obtain ⟨s,hs,_,_,he⟩ := M.representative O.range (by decide) z
  have hc : C2 R (CapillaryLp.lift s) := fun _ hx => (w_cd2 _).mul (hs _ hx)
  have ho := O.affine_eq he
  rw [J.atPoint_apply,h.affine _ x.2,O.affine z x.2,J.secondAt_apply,
    J.second_eq O.range.pos (by decide) ((h.affine _).trans ho) hc x.2,
    M.second_eq O.range.pos (by decide) ho hc x.2,matOf_Hess,jetValue_hess,
    O.symmetric z s hs he x.2]
  exact ⟨rfl,rfl,rfl⟩

theorem limits (hc : 0 < c) (hw : w₀ ∈ closure (U '' sectionSet H C c δ)) (x : disk n R) :
    0 < J.atPoint x w₀ ∧ (∀ b, 0 ≤ J.secondAt x w₀ b b) ∧
      δ ≤ jetValue k x.val (matOf n (J.secondAt x w₀)) := by
  have hp : c*w x.val/2 ≤ J.atPoint x w₀ := by
    refine closure_minimal (s:=U '' sectionSet H C c δ)
      (t:={y | c*w x.val/2 ≤ J.atPoint x y}) ?_ (isClosed_le continuous_const (J.atPoint x).continuous) hw
    rintro _ ⟨z,hz,rfl⟩
    change c*w x.val/2 ≤ J.atPoint x (U z)
    rw [(h.coefficient_jet z x).1]
    linarith [mul_le_mul_of_nonneg_right (((Operators.closed_bounds hz.1).2 x x.2).1) (w_pos x.val).le]
  refine ⟨lt_of_lt_of_le (by have := w_pos x.val; positivity) hp,fun b => ?_,?_⟩
  · have hh : Continuous (fun y => J.secondAt x y b b) :=
      ((J.secondAt x).continuous.clm_apply continuous_const).clm_apply continuous_const
    refine closure_minimal (s:=U '' sectionSet H C c δ)
      (t:={y | 0 ≤ J.secondAt x y b b}) ?_ (isClosed_le continuous_const hh) hw
    rintro _ ⟨z,hz,rfl⟩
    change 0 ≤ J.secondAt x (U z) b b
    rw [(h.coefficient_jet z x).2.1]
    have ha := ((Operators.closed_bounds hz.1).2 x x.2).2.1 b
    unfold Operators.form at ha
    simpa only [zero_mul] using (le_div_iff₀ (w_pos x.val)).mp ha
  have hh : Continuous (fun y => jetValue k x.val (matOf n (J.secondAt x y))) := by
    have hm : Continuous (fun A => md k A (Hess w x.val)) :=
      continuous_iff_continuousAt.mpr fun _ => (md_cd (contDiffAt_id (n:=∞)) contDiffAt_const k).continuousAt
    exact continuous_const.mul (hm.comp ((matOf n).continuous.comp (J.secondAt x).continuous))
  refine closure_minimal (s:=U '' sectionSet H C c δ)
    (t:={y | δ ≤ jetValue k x.val (matOf n (J.secondAt x y))}) ?_ (isClosed_le continuous_const hh) hw
  rintro _ ⟨z,hz,rfl⟩
  change δ ≤ jetValue k x.val (matOf n (J.secondAt x (U z)))
  rw [(h.coefficient_jet z x).2.2]
  exact ((Operators.closed_bounds hz.1).2 x x.2).2.2

end Restriction

end Frozen

end CapillaryLp.DiskSpace

end

/-! ## The shifted inverse on the compact set of coefficients -/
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

namespace Restriction

variable (h : Restriction O J U)
include h

theorem robin (hc : 0 < c) (hw : w₀ ∈ closure (U '' sectionSet H C c δ))
    (hu : C2 R u) (he : EqOn (J.function w₀) u (disk n R)) : Robin R u := by
  intro x hx
  let a : disk n R := ⟨x,mem_disk.mpr hx.le⟩
  have hh : J.gradAt a w₀ x = J.atPoint a w₀ := by
    refine closure_minimal (s:=U '' sectionSet H C c δ)
      (t:={y | J.gradAt a y x = J.atPoint a y}) ?_
      (isClosed_eq ((J.gradAt a).continuous.clm_apply continuous_const) (J.atPoint a).continuous) hw
    rintro _ ⟨z,hz,rfl⟩
    obtain ⟨v,hv,_,_,hr,hev,_⟩ := affine_rep H hc hz
    have hv' : C2 R v := fun _ _ => (hv.of_le (by norm_num : (2:WithTop ℕ∞) ≤ 4)).contDiffAt
    have hv'' := (h.affine z).trans hev
    change J.gradAt a (U z) x = J.atPoint a (U z)
    rw [J.gradAt_apply,J.atPoint_apply,J.grad_eq O.range.pos (by decide) hv'' hv' a.2,hv'' a.2]
    exact hr x hx
  rw [J.gradAt_apply,J.atPoint_apply,J.grad_eq O.range.pos (by decide) he hu a.2,he a.2] at hh
  exact hh

theorem eligible (hc : 0 < c) (hδ : 0 < δ) (hw : w₀ ∈ closure (U '' sectionSet H C c δ)) :
    ∃ u, Eligible R α k u ∧ EqOn (J.function w₀) u (disk n R) := by
  obtain ⟨u,hu,hu',hp,he⟩ := J.representative O.range (by decide) w₀
  refine ⟨u,⟨hu,hu'.down,hp,h.robin hc hw hu he,?_,?_,?_⟩,he⟩
  · intro x hx
    rw [← he hx,← J.atPoint_apply ⟨x,hx⟩]
    exact (h.limits hc hw _).1
  · intro x hx b
    rw [← J.second_eq O.range.pos (by decide) he hu hx,← J.secondAt_apply ⟨x,hx⟩]
    exact (h.limits hc hw _).2.1 b
  intro x hx
  have hi := (h.limits hc hw ⟨x,hx⟩).2.2
  rw [J.secondAt_apply,J.second_eq O.range.pos (by decide) he hu hx,matOf_Hess,jetValue_hess] at hi
  exact hδ.trans_le hi

theorem frozen_data (hs : System J N G D k d P)
    (hc : 0 < c) (hδ : 0 < δ) (hw : w₀ ∈ closure (U '' sectionSet H C c δ)) :
    (P w₀).IsInvertible ∧ ContinuousAt P w₀ := by
  obtain ⟨u,hu,he⟩ := h.eligible hc hδ hw
  exact ⟨hs.invertible hu he,hs.cont _ (fun x hx => by rw [he hx]; exact hu.pos x hx)⟩

theorem inverse_compact (hs : System J N G D k d P) (hc : 0 < c) (hδ : 0 < δ) :
    IsCompact ((fun y => (P y).inverse) '' closure (U '' sectionSet H C c δ)) := by
  apply (h.compact C c δ H).image_of_continuousOn
  intro y hy
  obtain ⟨hi,hp⟩ := h.frozen_data hs hc hδ hy
  exact ((hi.contDiffAt_map_inverse (n:=0)).continuousAt.comp (f:=P) hp).continuousWithinAt

end Restriction

end Frozen

end CapillaryLp.DiskSpace

end
