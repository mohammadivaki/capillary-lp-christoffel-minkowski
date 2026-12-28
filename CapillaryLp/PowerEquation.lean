import CapillaryLp.HolderExpInverse
import CapillaryLp.ClosedInclusion
import CapillaryLp.AdmissibleDomain

/-! ## Joint smoothness of real powers on the positive cone -/
noncomputable section

open Set Metric Filter Topology TauCeti
open scoped NNReal RealInnerProductSpace ContDiff

namespace CapillaryLp.DiskSpace

variable {ι : Type} {n : ℕ} {R : ℝ} {α : ℝ≥0} {x y : E n}
    {X Y Z : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {f f' : E n → X} {g : E n → Y} {D : E n → E n →L[ℝ] X} {m j : ℕ}
    {u v : E n → ℝ} {a b : E n}

namespace HolderModel

variable {N : HolderModel n R α m ℝ} {w₀ w₁ : N.Even}
  {F G : N.Even → N.Even} {L : N.Even →L[ℝ] N.Even →L[ℝ] N.Even}

theorem IsExp.log (h : IsExp N F) (hr : RangeCondition R α)
    (hz : Positive R (N.function w₀)) :
    ContDiffAt ℝ ∞ (Function.invFun F) w₀ ∧
    EqOn (N.function (Function.invFun F w₀)) (fun x => Real.log (N.function w₀ x)) (disk n R) := by
  obtain ⟨v,hv⟩ := N.of_even hr.low ((N.function_reg w₀).post hr.low (P:=Real.log)
    (fun _ hx => Real.contDiffAt_log.mpr (hz _ hx).ne'))
    (fun x hx => by rw [N.parity w₀ x hx])
  have he : F v = w₀ := N.ext_even hr.pos fun x hx => by
    rw [h.apply _ _ hx,hv hx,Real.exp_log (hz _ hx)]
  have he' : Function.invFun F w₀ = v := he ▸ Function.leftInverse_invFun (h.injective hr) v
  exact ⟨he ▸ h.smooth_inverse hr v,by rw [he']; exact hv⟩

structure IsPower (N : HolderModel n R α m ℝ) (P : ℝ × N.Even → N.Even) : Prop where
  smooth : ∀ t : ℝ × N.Even, Positive R (N.function t.2) → ContDiffAt ℝ ∞ P t
  apply : ∀ r z, Positive R (N.function z) →
    EqOn (N.function (P (r,z))) (fun x => N.function z x ^ r) (disk n R)

theorem power_exists (N : HolderModel n R α m ℝ) (hr : RangeCondition R α) :
    ∃ P, IsPower N P := by
  obtain ⟨F,hF⟩ := N.exp_exists hr
  let P (t : ℝ × N.Even) := F (t.1 • Function.invFun F t.2)
  refine ⟨P,fun t ht => ?_,fun r z hz x hx => ?_⟩
  · have hc := (hF.log hr ht).1.comp t contDiffAt_snd
    exact hF.smooth.contDiffAt.comp t (contDiffAt_fst.smul hc)
  change N.function (F (r • Function.invFun F z)) x = N.function z x ^ r
  rw [hF.apply _ _ hx,← N.atPoint_apply ⟨x,hx⟩,map_smul,N.atPoint_apply,
    (hF.log hr hz).2 hx,smul_eq_mul,Real.rpow_def_of_pos (hz _ hx),mul_comm]

end HolderModel

end CapillaryLp.DiskSpace

end

/-! ## The right-hand side of the family in Section 6 -/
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

variable {O : Operators M N k} {z z₀ : M.Even}
  {F : ℝ × M.Even → N.Even} {B : M.Even →L[ℝ] J.Boundary}

structure FamilyPower (M : HolderModel n R α 4 ℝ) (N : HolderModel n R α 2 ℝ)
    (k : ℕ) (p : ℝ) (φ : E n → ℝ) (F : ℝ × M.Even → N.Even) : Prop where
  smooth : ∀ t : ℝ × M.Even, Positive R (M.function t.2) → ContDiffAt ℝ ∞ F t
  apply : ∀ q z, Positive R (M.function z) →
    EqOn (N.function (F (q,z))) (fun x => M.function z x ^ (q-1) * psi k p φ q x) (disk n R)

theorem power_family (M : HolderModel n R α 4 ℝ) (N : HolderModel n R α 2 ℝ)
    (hr : RangeCondition R α) (hφ : Smooth R φ) (hp : Positive R φ) (he : EvenOn R φ)
    (k : ℕ) (p : ℝ) : ∃ F, FamilyPower M N k p φ F := by
  obtain ⟨L,hL⟩ := M.lowerMap N hr (by decide)
  obtain ⟨y,hy⟩ := N.of_even hr.low (regular_smooth hr.high.le hφ 2) he
  obtain ⟨P,hP⟩ := N.power_exists hr
  obtain ⟨A,hA⟩ := N.bilinear hr
  have hy' : Positive R (N.function y) := fun x hx => by rw [hy hx]; exact hp _ hx
  have hl (z) (hz : Positive R (M.function z)) : Positive R (N.function (L z)) :=
    fun x hx => by rw [hL z hx]; exact hz _ hx
  let f (z : ℝ × M.Even) := (z.1-1,L z.2)
  let g (z : ℝ × M.Even) := ((z.1 + (k:ℝ) - 1) / (p + k - 1),y)
  have hf : ContDiff ℝ ∞ f :=
    (contDiff_fst.sub contDiff_const).prodMk (L.contDiff.comp contDiff_snd)
  have hg : ContDiff ℝ ∞ g := by
    unfold g
    simp only [div_eq_mul_inv]
    fun_prop
  refine ⟨fun z => A (P (f z)) (P (g z)),fun t ht => ?_,fun q z hz x hx => ?_⟩
  · have hs := (hP.smooth (f t) (hl t.2 ht)).comp t hf.contDiffAt
    have hs' := (hP.smooth (g t) hy').comp t hg.contDiffAt
    exact (A.contDiff.contDiffAt.comp t hs).clm_apply hs'
  rw [hA _ _ hx]
  simp only [f,g,hP.apply _ _ (hl _ hz) hx,hP.apply _ _ hy' hx,hL z hx,hy hx,psi]

end CapillaryLp.DiskSpace

end

/-! ## The pair of interior and oblique boundary operators in Section 6 -/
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

variable {O : Operators M N k} {z z₀ : M.Even}
  {F : ℝ × M.Even → N.Even} {B : M.Even →L[ℝ] J.Boundary}

structure FamilySystem (O : Operators M N k) (J : HolderModel n R α 3 ℝ)
    (p : ℝ) (φ : E n → ℝ) where
  power : ℝ × M.Even → N.Even
  boundary : M.Even →L[ℝ] J.Boundary
  rhs : FamilyPower M N k p φ power
  robin : ∀ z (x : Rim n R), J.boundaryAt x (boundary z) =
    M.gradient z x (mu R x) - R⁻¹ * M.function z x

theorem family_nonempty (O : Operators M N k) (J : HolderModel n R α 3 ℝ)
    (hk : 1 ≤ k) (hkn : k < n) (hφ : Smooth R φ) (hp : Positive R φ)
    (he : EvenOn R φ) (p : ℝ) : Nonempty (FamilySystem O J p φ) := by
  obtain ⟨F,hF⟩ := power_family M N O.range hφ hp he k p
  have h : Background R k (model (n:=n) R) :=
    ⟨hk,hkn,fun _ _ => (model_smooth R).contDiffAt,model_cap n R,
      model_positive n O.range.pos,model_even n R⟩
  have hi := (h.hom_fourth O.range).full O.range (sigmaOperator_data O.range.pos h.smooth h.even k)
  obtain ⟨L,hL⟩ := hi.spherical M N J O.range
  let B := ContinuousLinearMap.snd ℝ N.Even J.Boundary ∘L L.toContinuousLinearMap
  refine ⟨F,B,hF,fun z x => ?_⟩
  obtain ⟨u,hc,_,_,hu⟩ := M.representative O.range (by decide) z
  have hx := mem_disk.mpr x.2.le
  rw [M.grad_eq O.range.pos (by decide) hu hc hx,hu hx]
  exact ((hL z u hc hu).2 x).symm.trans (boundary_spherical O.range.pos (hc.diff hx))

namespace FamilySystem

variable (H : FamilySystem O J p φ)

def equation (t : ℝ × M.Even) : N.Even × J.Boundary :=
  (O.S t.2 - H.power t,H.boundary t.2)

theorem smooth (t : ℝ × M.Even) (ht : Positive R (M.function t.2)) :
    ContDiffAt ℝ ∞ H.equation t :=
  ((O.smooth.contDiffAt.comp t contDiffAt_snd).sub (H.rhs.smooth t ht)).prodMk
    (H.boundary.contDiff.contDiffAt.comp t contDiffAt_snd)

theorem equation_zero (hz : Positive R (M.function z)) :
    H.equation (q,z) = 0 ↔ O.zero q (psi k p φ q) z := by
  constructor
  · intro h
    have hu : O.S z = H.power (q,z) := sub_eq_zero.mp (congrArg Prod.fst h)
    have hv : H.boundary z = 0 := congrArg Prod.snd h
    refine ⟨fun x hx => by rw [hu]; exact H.rhs.apply q z hz hx,fun x hx => ?_⟩
    exact sub_eq_zero.mp ((H.robin z ⟨x,hx⟩).symm.trans (by rw [hv,map_zero]))
  intro h
  refine Prod.ext (sub_eq_zero.mpr (N.ext_even O.range.pos (fun x hx => (h.1 x hx).trans
    (H.rhs.apply q z hz hx).symm))) (J.boundary_ext fun x => ?_)
  change J.boundaryAt x (H.boundary z) = J.boundaryAt x 0
  rw [H.robin,h.2 _ x.2,sub_self,map_zero]

end FamilySystem

end CapillaryLp.DiskSpace

end

/-! ## The linearized equation for the full power family -/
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

variable {O : Operators M N k} {z z₀ : M.Even}
  {F : ℝ × M.Even → N.Even} {B : M.Even →L[ℝ] J.Boundary}

variable {d : ℝ} {g₀ : E n → ℝ}

def shiftedSigma (k : ℕ) (d : ℝ) (u v : E n → ℝ) (x : E n) :=
  linearOp (sigmaOperator k u) v x - d * (sigma k u x / u x) * v x

theorem shifted_formula (hkn : k ≤ n) (u v : E n → ℝ) (d R : ℝ) (x : E n) :
    shiftedSigma k d u v x = sigmaFactor k x *
      ((k:ℝ) * mixedVariation k u (model R) v x -
        d * (mixedHess k u (model R) x / u x) * v x) := by
  rw [shiftedSigma,linearOp,sigmaOperator_apply hkn,← jetValue_hess,jetValue,
    mixedVariation,mixedHess,Hess_model]
  ring

theorem Background.shifted_kernel (h : Background R k u) (hR : 0 < R)
    (hd : 0 ≤ d) (hdk : d < k) (hv : C2 R v) (he : EvenOn R v) (hr : Robin R v)
    (hz : EqOn (shiftedSigma k d u v) 0 (disk n R)) : EqOn v 0 (disk n R) := by
  apply linear_kernel hR h.low h.high h.cap h.pos (model_cap n R)
    (model_positive n hR) hv hr he hd hdk
  intro x hx
  have hh := hz hx
  rw [shifted_formula h.high.le u v d R,Pi.zero_apply] at hh
  exact (mul_eq_zero.mp hh).resolve_left (sigmaFactor_pos h.high.le _).ne'

theorem Background.shifted_solve (h : Background R k u) (hr : RangeCondition R α)
    (hd : 0 ≤ d) (hdk : d < k) (hf : Regular R α 0 g₀) (he : EvenOn R g₀) :
    ∃ v, C2 R v ∧ Regular R α 2 v ∧ EvenOn R v ∧ Robin R v ∧
      EqOn (shiftedSigma k d u v) g₀ (disk n R) := by
  obtain ⟨U,hU⟩ := bundle_c3 (α:=α) hr.high.le
    (fun _ hx => (h.smooth _ hx).of_le (by simp)) h.cap.robin h.even
  obtain ⟨W,hW⟩ := exists_model (R:=R) n hr.high.le
  have hu := strict_of_eq hr.pos h.cap h.pos hU
  have hw := strict_of_eq hr.pos (model_cap n R) (model_positive n hr.pos) hW
  have hI : RegularInput k ((d,W),U) := ⟨hu,hw,hd,hdk⟩
  let g (x : E n) := u x ^ (-d) * (g₀ x / sigmaFactor k x)
  have hc : Smooth R (fun x => u x ^ (-d)) :=
    fun _ hx => (h.smooth _ hx).rpow_const_of_ne (h.pos _ hx).ne'
  have hg : Regular R α 0 g := (regular_smooth hr.high.le hc 0).mul
    (hf.div (regular_smooth hr.high.le (fun _ _ => (sigmaFactor_cd n k).contDiffAt) _)
      hr.low (fun x _ => (sigmaFactor_pos h.high.le x).ne')) hr.low
  have he' : EvenOn R g := fun x hx => by simp [g,h.even _ hx,he _ hx,sigmaFactor]
  obtain ⟨K,hK⟩ := hg.holds
  obtain ⟨v,hv⟩ := derivative_surjective hr.pos hr.low hr.high h.low h.high hI
    (datum α (hg.cont hr.low) hK he')
  refine ⟨lift v,lift_c2 hr.pos _,Regular.of_hess (m:=0) hr.high.le (lift_c2 hr.pos _)
    (D2_holds hr.pos v),lift_even v,lift_robin hr.pos v,?_⟩
  intro x hx
  have hh := (derivative_apply hr.pos h.high.le hI.left.pos v ⟨x,hx⟩).symm
  rw [hv] at hh
  change variation k ((d,W),U) v x = g x at hh
  simp only [variation,g,mixedVariation,mixedHess,hU hx,
    disk_Hess_eq hr.pos hu.cap.reg h.cap.reg hU hx,
    disk_Hess_eq hr.pos hw.cap.reg (model_cap n R).reg hW hx] at hh
  have hq := mul_left_cancel₀ (Real.rpow_pos_of_pos (h.pos _ hx) (-d)).ne' hh
  rw [shifted_formula h.high.le u _ d R,mixedVariation,mixedHess,hq]
  exact mul_div_cancel₀ _ (sigmaFactor_pos h.high.le _).ne'

end CapillaryLp.DiskSpace

end

/-! ## Fourth-order regularity for the shifted equation -/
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

variable {O : Operators M N k} {z z₀ : M.Even}
  {F : ℝ × M.Even → N.Even} {B : M.Even →L[ℝ] J.Boundary}

variable {d : ℝ} {g₀ : E n → ℝ}

theorem Background.smooth_sigma (h : Background R k u) : Smooth R (sigma k u) := by
  have hw : Smooth R (w (n:=n)) := fun _ _ => w_smooth.contDiffAt
  have he : sigma k u = fun x => sigmaFactor k x * md k (Hess u x) (Hess w x) :=
    funext fun _ => (jetValue_hess _ _ _).symm
  rw [he]
  exact fun _ hx => (sigmaFactor_cd n k).contDiffAt.mul
    (md_cd (h.smooth.hessian _ hx) (hw.hessian _ hx) k)

theorem Background.shifted_four (h : Background R k u) (hr : RangeCondition R α)
    (hd : 0 ≤ d) (hdk : d < k) (hf : Regular R α 2 g₀) (he : EvenOn R g₀) :
    ∃ v, C2 R v ∧ Regular R α 4 v ∧ EvenOn R v ∧ Robin R v ∧
      EqOn (shiftedSigma k d u v) g₀ (disk n R) := by
  obtain ⟨v,hv,hv',he',hb,hl⟩ := h.shifted_solve hr hd hdk hf.down.down he
  have ha := sigmaOperator_principal hr h.smooth h.even h.cap h.low h.high
  have hs := (sigmaOperator_data hr.pos h.smooth h.even k).smooth
  have hn := lt_of_le_of_lt (Nat.zero_le k) h.high
  have hc : Smooth R (fun x => d * (sigma k u x / u x)) :=
    fun _ hx => contDiffAt_const.mul
      ((h.smooth_sigma _ hx).div (h.smooth _ hx) (h.pos _ hx).ne')
  have hg := hf.add ((regular_smooth hr.high.le hc 2).mul hv' hr.low)
  refine ⟨v,hv,linear_four hr hn ha hs hv hb hv' (hg.congr ?_),he',hb,hl⟩
  intro x hx
  exact (sub_eq_iff_eq_add.mp (hl hx)).symm

theorem Background.shifted_support (h : Background R k u) (hr : RangeCondition R α)
    (hd : 0 ≤ d) (hdk : d < k) (hf : Regular R α 2 g₀) (he : EvenOn R g₀) :
    ∃ v, C2 R v ∧ Regular R α 4 v ∧ EvenOn R v ∧
      (∀ x : Rim n R, fderiv ℝ v x (mu R x) = R⁻¹ * v x) ∧
      EqOn (shiftedSigma k d u (CapillaryLp.lift v)) g₀ (disk n R) := by
  obtain ⟨v,hv,hv',he',hb,hl⟩ := h.shifted_four hr hd hdk hf he
  have hw : Smooth R (w (n:=n)) := fun _ _ => w_smooth.contDiffAt
  refine ⟨support v,fun _ hx => support_cd2 (hv _ hx),
    hv'.div (regular_smooth hr.high.le hw _) hr.low (fun _ _ => (w_pos _).ne'),
    fun x hx => by rw [support,support,w_neg,he' x hx],fun x => ?_,by rwa [lift_support]⟩
  have hc := boundary_spherical hr.pos (u:=support v) (x:=x.val)
    (cd2_diff (support_cd2 (hv _ (mem_disk.mpr x.2.le))))
  rw [lift_support,boundaryOp,hb x x.2,sub_self,mul_zero] at hc
  exact sub_eq_zero.mp hc.symm

end CapillaryLp.DiskSpace

end

/-! ## Evaluation of the partial Fréchet derivative in the support variable -/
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

variable {O : Operators M N k} {z z₀ : M.Even}
  {F : ℝ × M.Even → N.Even} {B : M.Even →L[ℝ] J.Boundary}

variable {d : ℝ} {g₀ : E n → ℝ}

theorem HolderModel.positive_open (M : HolderModel n R α m ℝ) (ha : 0 < α) :
    IsOpen {z | Positive R (M.function z)} := by
  have he : {z | Positive R (M.function z)} = {z | ∀ x : disk n R, 0 < M.function z x} := by
    ext z
    exact ⟨fun h x => h _ x.2,fun h x hx => h ⟨x,hx⟩⟩
  rw [he]
  exact Operators.open_all (M.joint ha) 0

theorem FamilyPower.hasDeriv (h : FamilyPower M N k p φ F) (hr : RangeCondition R α)
    (hu : Positive R (M.function z₀)) (q : ℝ) (z : M.Even) (hx : x ∈ disk n R) :
    HasDerivAt (fun t : ℝ => N.function (F (q,z₀+t • z)) x)
      ((q-1) * (M.function z₀ x ^ (q-1) * psi k p φ q x / M.function z₀ x) *
        M.function z x) 0 := by
  have hp := hu x hx
  have hf := (affine_deriv (M.function z₀ x) (M.function z x)).rpow_const (p:=q-1)
    (Or.inl (by simpa using hp.ne'))
  have hg := hf.mul_const (psi k p φ q x)
  have he : ∀ᶠ t : ℝ in 𝓝 0, Positive R (M.function (z₀+t • z)) :=
    (affine_deriv z₀ z).continuousAt.eventually
      ((M.positive_open hr.low).eventually_mem (show z₀+(0:ℝ) • z ∈ {y |
        Positive R (M.function y)} by simpa using hu))
  refine HasDerivAt.congr_of_eventuallyEq (HasDerivAt.congr_deriv hg ?_) ?_
  · simp only [zero_smul,add_zero,Real.rpow_sub_one hp.ne']
    ring
  filter_upwards [he] with t ht
  rw [h.apply q _ ht hx]
  simp only [← M.atPoint_apply ⟨x,hx⟩,map_add,map_smul,smul_eq_mul]

theorem FamilyPower.deriv (h : FamilyPower M N k p φ F) (hr : RangeCondition R α)
    (hu : Positive R (M.function z₀)) (q : ℝ) (z : M.Even) (hx : x ∈ disk n R) :
    N.function (fderiv ℝ (fun y => F (q,y)) z₀ z) x =
      (q-1) * (M.function z₀ x ^ (q-1) * psi k p φ q x / M.function z₀ x) *
        M.function z x := by
  let g (t : ℝ) := z₀ + t • z
  have hg : HasDerivAt g z 0 := affine_deriv _ _
  have hs : HasFDerivAt (fun y => F (q,y)) (fderiv ℝ (fun y => F (q,y)) z₀) (g 0) := by
    rw [show g 0 = z₀ by simp [g]]
    exact (((h.smooth (q,z₀) hu).comp z₀ (contDiffAt_const.prodMk contDiffAt_id)).differentiableAt
      (by simp)).hasFDerivAt
  have ht := (N.atPoint ⟨x,hx⟩).hasFDerivAt.comp_hasDerivAt 0 (hs.comp_hasDerivAt 0 hg)
  rw [← N.atPoint_apply ⟨x,hx⟩]
  refine ht.unique ((h.hasDeriv hr hu q z hx).congr_of_eventuallyEq ?_)
  filter_upwards with t
  exact N.atPoint_apply _ _

end CapillaryLp.DiskSpace

end

/-! ## The linearization at a solution of the power family -/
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

variable {O : Operators M N k} {z z₀ : M.Even}
  {F : ℝ × M.Even → N.Even} {B : M.Even →L[ℝ] J.Boundary}

variable {d : ℝ} {g₀ : E n → ℝ}

namespace FamilySystem

variable (H : FamilySystem O J p φ)

def linearization (q : ℝ) (z₀ : M.Even) : M.Even →L[ℝ] N.Even × J.Boundary :=
  ((fderiv ℝ O.S z₀) - (fderiv ℝ (fun y => H.power (q,y)) z₀)).prod H.boundary

theorem has_deriv (q : ℝ) (hz : Positive R (M.function z₀)) :
    HasFDerivAt (fun y => H.equation (q,y)) (H.linearization q z₀) z₀ := by
  have hc : ContDiffAt ℝ ∞ (fun y => H.power (q,y)) z₀ :=
    (H.rhs.smooth (q,z₀) hz).comp z₀ (contDiffAt_const.prodMk contDiffAt_id)
  exact (((O.smooth.differentiable (by simp) _).hasFDerivAt).sub
    (hc.differentiableAt (by simp)).hasFDerivAt).prodMk H.boundary.hasFDerivAt

theorem positive (hu : Positive R u) (he : EqOn (M.function z₀) (support u) (disk n R)) :
    Positive R (M.function z₀) := fun x hx => by rw [he hx]; exact support_pos hu _ hx

theorem interior_value (hkn : k ≤ n) (hu : Solves R k q (psi k p φ q) u)
    (he : EqOn (M.function z₀) (support u) (disk n R)) (hv : C2 R v)
    (he' : EqOn (M.function z) v (disk n R)) :
    EqOn (N.function (H.linearization q z₀ z).1)
      (shiftedSigma k (q-1) u (CapillaryLp.lift v)) (disk n R) := by
  have hs : EvaluatesSigma M N k O.S := O.symmetric
  have hd := hs.deriv_at_support O.smooth hkn hu.cap.reg hv he he'
  intro x hx
  have hp := hu.pos _ hx
  have hw := w_pos x
  change N.function (fderiv ℝ O.S z₀ z - fderiv ℝ (fun y => H.power (q,y)) z₀ z) x = _
  rw [← N.atPoint_apply ⟨x,hx⟩,map_sub,N.atPoint_apply,N.atPoint_apply,hd hx,
    H.rhs.deriv O.range (positive hu.pos he) q z hx,he hx,he' hx,← hu.eqn x hx,
    shiftedSigma,support,CapillaryLp.lift]
  field_simp

theorem boundary_value (q : ℝ) (z₀ : M.Even) (hv : C2 R v)
    (he : EqOn (M.function z) v (disk n R)) (x : Rim n R) :
    J.boundaryAt x (H.linearization q z₀ z).2 =
      boundaryOp (conormalFactor R) (CapillaryLp.lift v) x := by
  have hx := mem_disk.mpr x.2.le
  change J.boundaryAt x (H.boundary z) = _
  rw [H.robin,M.grad_eq O.range.pos (by decide) he hv hx,he hx,
    boundary_spherical O.range.pos (hv.diff hx)]

end FamilySystem

end CapillaryLp.DiskSpace

end

/-! ## Invertibility throughout the interval of exponents -/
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

variable {O : Operators M N k} {z z₀ : M.Even}
  {F : ℝ × M.Even → N.Even} {B : M.Even →L[ℝ] J.Boundary}

variable {d : ℝ} {g₀ : E n → ℝ}

namespace FamilySystem

variable (H : FamilySystem O J p φ)

theorem linear_injective (h : Background R k u) (hu : Solves R k q (psi k p φ q) u)
    (hq : 1 ≤ q) (hqk : q < k+1) (he : EqOn (M.function z₀) (support u) (disk n R)) :
    Function.Injective (H.linearization q z₀) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro z hz
  obtain ⟨v,hv,_,he',hv'⟩ := M.representative O.range (by decide) z
  have hc : C2 R (CapillaryLp.lift v) := fun x hx => (w_cd2 x).mul (hv _ hx)
  have he'' : EvenOn R (CapillaryLp.lift v) :=
    fun x hx => by rw [CapillaryLp.lift,CapillaryLp.lift,w_neg,he' _ hx]
  have hb : Robin R (CapillaryLp.lift v) := by
    intro x hx
    have hh := H.boundary_value q z₀ hv hv' ⟨x,hx⟩
    rw [hz,Prod.snd_zero,map_zero,boundaryOp] at hh
    have hp : 0 < conormalFactor R x := div_pos (w_pos _) O.range.pos
    exact sub_eq_zero.mp ((mul_eq_zero.mp hh.symm).resolve_left hp.ne')
  have hf : EqOn (shiftedSigma k (q-1) u (CapillaryLp.lift v)) 0 (disk n R) := by
    have hh := (H.interior_value h.high.le hu he hv hv').symm
    rw [hz,Prod.fst_zero] at hh
    simpa [HolderModel.function] using hh
  have hh := h.shifted_kernel O.range.pos (sub_nonneg.mpr hq) (by linarith) hc he'' hb hf
  refine M.ext_even O.range.pos fun x hx => ?_
  rw [hv' hx,← M.atPoint_apply ⟨x,hx⟩,map_zero]
  exact (mul_eq_zero.mp (hh hx)).resolve_left (w_pos x).ne'

theorem boundary_onto (h : Background R k u) (b : J.Boundary) :
    ∃ z, H.boundary z = b := by
  have hi := (h.hom_fourth O.range).full O.range (sigmaOperator_data O.range.pos h.smooth h.even k)
  obtain ⟨L,hL⟩ := hi.spherical M N J O.range
  obtain ⟨z,hz⟩ := L.surjective (0,b)
  obtain ⟨v,hv,_,_,hv'⟩ := M.representative O.range (by decide) z
  refine ⟨z,J.boundary_ext fun x => ?_⟩
  have he := (hL z v hv hv').2 x
  rw [hz] at he
  exact (H.boundary_value 1 0 hv hv' x).trans he

theorem interior_onto (h : Background R k u) (hu : Solves R k q (psi k p φ q) u)
    (hq : 1 ≤ q) (hqk : q < k+1) (he : EqOn (M.function z₀) (support u) (disk n R))
    (f : N.Even) : ∃ z, H.linearization q z₀ z = (f,0) := by
  obtain ⟨v,hv,hv',he',hb,hl⟩ := h.shifted_support O.range
    (sub_nonneg.mpr hq) (by linarith) (N.function_reg f) (N.parity f)
  obtain ⟨z,hz⟩ := M.of_even O.range.low hv' he'
  refine ⟨z,Prod.ext (N.ext_even O.range.pos
    ((H.interior_value h.high.le hu he hv hz).trans hl)) (J.boundary_ext fun x => ?_)⟩
  rw [H.boundary_value q z₀ hv hz x,boundary_spherical O.range.pos
    (hv.diff (mem_disk.mpr x.2.le)),hb,sub_self,Prod.snd,map_zero]

theorem bijective (h : Background R k u) (hu : Solves R k q (psi k p φ q) u)
    (hq : 1 ≤ q) (hqk : q < k+1) (he : EqOn (M.function z₀) (support u) (disk n R)) :
    Function.Bijective (H.linearization q z₀) := by
  refine ⟨H.linear_injective h hu hq hqk he,?_⟩
  rintro ⟨f,b⟩
  obtain ⟨z,hz⟩ := H.boundary_onto h b
  obtain ⟨v,hv⟩ := H.interior_onto h hu hq hqk he (f - (H.linearization q z₀ z).1)
  refine ⟨v+z,?_⟩
  rw [map_add,hv]
  exact Prod.ext (sub_add_cancel _ _) ((zero_add _).trans hz)

end FamilySystem

end CapillaryLp.DiskSpace

end

/-! ## The equation and its differential on the closure of the open set -/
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

variable {O : Operators M N k} {z z₀ : M.Even}
  {F : ℝ × M.Even → N.Even} {B : M.Even →L[ℝ] J.Boundary}

variable {d : ℝ} {g₀ : E n → ℝ}

namespace FamilySystem

variable (H : FamilySystem O J p φ)

variable {M' : HolderModel n (Real.tan θ) α 4 ℝ} {N' : HolderModel n (Real.tan θ) α 2 ℝ}
  {J' : HolderModel n (Real.tan θ) α 3 ℝ} {O' : Operators M' N' k} {z' : M'.Even} {r : ℝ}
  {H' : FamilySystem O' J' p φ}

theorem closed_pos (hc : 0 < c) (hz : z ∈ closure (O.domain C c δ)) :
    Positive R (M.function z) := by
  intro x hx
  linarith [((Operators.closed_bounds hz).2 x hx).1]

theorem closed_smooth (hc : 0 < c) (hz : z ∈ closure (O.domain C c δ)) (q : ℝ) :
    ContDiffAt ℝ ∞ H.equation (q,z) := H.smooth _ (closed_pos hc hz)

theorem closed_zero (hc : 0 < c) (hz : z ∈ closure (O.domain C c δ)) :
    H.equation (q,z) = 0 ↔ O.zero q (psi k p φ q) z := H.equation_zero (closed_pos hc hz)

theorem partial_eq (q : ℝ) (hz : Positive R (M.function z)) :
    fderiv ℝ H.equation (q,z) ∘L ContinuousLinearMap.inr ℝ ℝ M.Even = H.linearization q z := by
  have hc := (H.smooth (q,z) hz).differentiableAt (by simp)
  have he : HasFDerivAt (fun w : M.Even => (q,w)) (ContinuousLinearMap.inr ℝ ℝ M.Even) z :=
    (hasFDerivAt_const q z).prodMk (hasFDerivAt_id _)
  exact (hc.hasFDerivAt.comp z he).unique (H.has_deriv q hz)

theorem unique_zero (H' : FamilySystem O' J' p φ)
    (h : Operators.Margin M' k p φ C c δ) (hr : C < r)
    (hk : 1 ≤ k) (hkn : k < n) (hp : 1 < p) (hpk : p < k+1)
    (hθ : Acute θ) (hφ : Admissible θ k p φ) (hq : q ∈ Icc 1 p) :
    ∃! z, z ∈ closure (O'.domain r c δ) ∧ H'.equation (q,z) = 0 := by
  obtain ⟨z,⟨hz,hf⟩,hu⟩ := h.unique hr hk hkn hp hpk hθ hφ hq O'
  exact ⟨z,⟨hz,(H'.closed_zero h.lower hz).mpr hf⟩,
    fun y hy => hu y ⟨hy.1,(H'.closed_zero h.lower hy.1).mp hy.2⟩⟩

theorem root_data (h : Operators.Margin M' k p φ C c δ) (hr : C < r)
    (hk : 1 ≤ k) (hkn : k < n) (hp : 1 < p) (hpk : p < k+1)
    (hθ : Acute θ) (hφ : Admissible θ k p φ) (hq : q ∈ Icc 1 p)
    (hz : z' ∈ closure (O'.domain r c δ)) (hf : H'.equation (q,z') = 0) :
    z' ∈ O'.domain r c δ ∧
    Function.Bijective (fderiv ℝ H'.equation (q,z') ∘L ContinuousLinearMap.inr ℝ ℝ M'.Even) := by
  have ha := (H'.closed_zero h.lower hz).mp hf
  obtain ⟨v,hv,hw⟩ := Operators.closed_weak h.lower hkn.le hz ha
  have hqk := hq.2.trans_lt hpk
  obtain ⟨u,hu,he,hs,hh⟩ := hw.smooth_rep hθ hk hkn hq.1 hqk (hφ.power hk hp.le hq.1)
  have hb : Background (Real.tan θ) k u := ⟨hk,hkn,hs,hu.cap,hu.pos,he⟩
  rw [H'.partial_eq q (closed_pos h.lower hz)]
  exact ⟨h.interior hr hkn.le hq hz ha,H'.bijective hb hu hq.1 hqk (hv.trans hh.symm)⟩

end FamilySystem

end CapillaryLp.DiskSpace

end

/-! ## Smoothness of the unique family of zeros on a compact interval -/
noncomputable section

open Set Metric Filter Topology TauCeti
open scoped NNReal RealInnerProductSpace ContDiff

namespace CapillaryLp.DiskSpace

variable {ι : Type} {n : ℕ} {R : ℝ} {α : ℝ≥0} {x y : E n}
    {X Y Z : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {f f' : E n → X} {g : E n → Y} {D : E n → E n →L[ℝ] X} {m j : ℕ}
    {u v : E n → ℝ} {a b : E n}

variable [CompleteSpace X] [CompleteSpace Y]

structure SimpleFamily (I : Set ℝ) (U : Set X) (F : ℝ × X → Y) : Prop where
  open_domain : IsOpen U
  bounded : Bornology.IsBounded U
  smooth : ∀ q ∈ I, ∀ z ∈ closure U, ContDiffAt ℝ ∞ F (q,z)
  unique : ∀ q ∈ I, ∃! z, z ∈ closure U ∧ F (q,z) = 0
  regular : ∀ q ∈ I, ∀ z ∈ closure U, F (q,z) = 0 → z ∈ U ∧
    Function.Bijective (fderiv ℝ F (q,z) ∘L ContinuousLinearMap.inr ℝ ℝ X)

variable {I : Set ℝ} {U : Set X} {F : ℝ × X → Y} {V : ℝ → X}

namespace SimpleFamily

theorem smooth_on (h : SimpleFamily I U F)
    (hv : ∀ q ∈ I, V q ∈ closure U ∧ F (q,V q) = 0) : ContDiffOn ℝ ∞ V I := by
  intro q hq
  obtain ⟨hz,hf⟩ := hv q hq
  obtain ⟨hu,hd⟩ := h.regular q hq _ hz hf
  obtain ⟨G,hG,he,hr,_⟩ := local_branch (h.smooth q hq _ hz) hd
  simp only [hf] at hG he hr
  have hc : ContDiffAt ℝ ∞ (fun t => G (t,0)) q :=
    hG.comp q (contDiffAt_id.prodMk contDiffAt_const)
  have ht := hc.continuousAt.tendsto
  rw [he] at ht
  have hs : Tendsto (fun t : ℝ => (t,(0:Y))) (𝓝 q) (𝓝 (q,0)) :=
    tendsto_id.prodMk_nhds tendsto_const_nhds
  refine hc.contDiffWithinAt.congr_of_eventuallyEq_of_mem ?_ hq
  filter_upwards [self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (ht.eventually_mem (h.open_domain.mem_nhds hu)),
    mem_nhdsWithin_of_mem_nhds (hs.eventually hr)] with t hti ht' hf'
  exact (h.unique t hti).unique (hv t hti) ⟨subset_closure ht',hf'⟩

theorem branch (h : SimpleFamily I U F) :
    ∃ V : ℝ → X, ContDiffOn ℝ ∞ V I ∧
      ∀ q ∈ I, V q ∈ U ∧ F (q,V q) = 0 ∧
        ∀ z ∈ closure U, F (q,z) = 0 ↔ z = V q := by
  have he (q : ℝ) : ∃ z, q ∈ I → z ∈ closure U ∧ F (q,z) = 0 := by
    by_cases hq : q ∈ I
    · obtain ⟨z,hz,_⟩ := h.unique q hq
      exact ⟨z,fun _ => hz⟩
    exact ⟨0,fun h => (hq h).elim⟩
  choose V hV using he
  refine ⟨V,h.smooth_on hV,fun q hq => ?_⟩
  obtain ⟨hz,hf⟩ := hV q hq
  exact ⟨(h.regular q hq _ hz hf).1,hf,fun z hz' =>
    ⟨fun h' => (h.unique q hq).unique ⟨hz',h'⟩ ⟨hz,hf⟩,fun h' => by rwa [h']⟩⟩

theorem compact (h : SimpleFamily I U F) (hi : IsCompact I) :
    IsCompact {t : ℝ × X | t.1 ∈ I ∧ t.2 ∈ closure U ∧ F t = 0} := by
  obtain ⟨V,hv,he⟩ := h.branch
  have hh : {t : ℝ × X | t.1 ∈ I ∧ t.2 ∈ closure U ∧ F t = 0} =
      (fun q => (q,V q)) '' I := by
    ext ⟨q,z⟩
    constructor
    · rintro ⟨hq,hz,hf⟩
      exact ⟨q,hq,Prod.ext rfl (((he q hq).2.2 z hz).mp hf).symm⟩
    rintro ⟨t,ht,ht'⟩
    rw [← ht']
    exact ⟨ht,subset_closure (he t ht).1,(he t ht).2.1⟩
  rw [hh]
  exact hi.image_of_continuousOn (continuousOn_id.prodMk hv.continuousOn)

end SimpleFamily

end CapillaryLp.DiskSpace

end

/-! ## The open set, the equation and its smooth family of zeros -/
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

variable {O : Operators M N k} {z z₀ : M.Even}
  {F : ℝ × M.Even → N.Even} {B : M.Even →L[ℝ] J.Boundary}

variable (M' : HolderModel n (Real.tan θ) α 4 ℝ) (N' : HolderModel n (Real.tan θ) α 2 ℝ)
  (J' : HolderModel n (Real.tan θ) α 3 ℝ)

theorem section_6_system (hk : 1 ≤ k) (hkn : k < n) (hp : 1 < p) (hpk : p < k+1)
    (hθ : Acute θ) (hφ : Admissible θ k p φ) (ha : 0 < α) (ha' : α < 1) :
    ∃ (O : Operators M' N' k) (H : FamilySystem O J' p φ) (C c δ : ℝ),
      Operators.Margin M' k p φ C c δ ∧
      ∀ r > C, SimpleFamily (Icc 1 p) (O.domain r c δ) H.equation := by
  have hr : RangeCondition (Real.tan θ) α := ⟨hθ.tan_pos,ha,ha'⟩
  obtain ⟨O⟩ := operators_nonempty M' N' k hr
  obtain ⟨H⟩ := family_nonempty O J' hk hkn hφ.smooth hφ.pos hφ.even p
  obtain ⟨C,c,δ,h⟩ := Operators.margin_exists M' hk hkn hp hpk hθ hφ hr
  exact ⟨O,H,C,c,δ,h,fun r hC =>
    ⟨O.domain_open,O.domain_bounded,fun q _ _ hz => H.closed_smooth h.lower hz q,
      fun _ hq => H.unique_zero h hC hk hkn hp hpk hθ hφ hq,
      fun _ hq _ hz hf => FamilySystem.root_data h hC hk hkn hp hpk hθ hφ hq hz hf⟩⟩

theorem section_6_fourth (hk : 1 ≤ k) (hkn : k < n) (hp : 1 < p) (hpk : p < k+1)
    (hθ : Acute θ) (hφ : Admissible θ k p φ) (ha : 0 < α) (ha' : α < 1) :
    ∃ V : ℝ → M'.Even, ContDiffOn ℝ ∞ V (Icc 1 p) ∧
      ∀ q ∈ Icc 1 p, ∃ u, Smooth (Real.tan θ) u ∧ EvenOn (Real.tan θ) u ∧
        Solves (Real.tan θ) k q (psi k p φ q) u ∧
        EqOn (M'.function (V q)) (support u) (disk n (Real.tan θ)) := by
  obtain ⟨O,H,C,c,δ,h,hf⟩ := section_6_system M' (diskModel _ _ _ 2)
    (diskModel _ _ _ 3) hk hkn hp hpk hθ hφ ha ha'
  obtain ⟨V,hV,he⟩ := (hf _ (lt_add_one C)).branch
  refine ⟨V,hV,fun q hq => ?_⟩
  obtain ⟨hz,hz',_⟩ := he q hq
  have hu := (H.closed_zero h.lower (subset_closure hz)).mp hz'
  obtain ⟨v,hv,hw⟩ := Operators.closed_weak h.lower hkn.le (subset_closure hz) hu
  obtain ⟨u,hs,he',hc,hh⟩ := hw.smooth_rep hθ hk hkn hq.1 (hq.2.trans_lt hpk)
    (hφ.power hk hp.le hq.1)
  exact ⟨u,hc,he',hs,hv.trans hh.symm⟩

end CapillaryLp.DiskSpace

end
