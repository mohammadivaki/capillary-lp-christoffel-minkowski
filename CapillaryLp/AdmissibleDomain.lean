import CapillaryLp.ClosedInclusion
import CapillaryLp.FrechetSystem
import CapillaryLp.PowerBranch

/-! ## The functions defining the open set in Section 6 -/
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

structure Operators (M : HolderModel n R α 4 ℝ) (N : HolderModel n R α 2 ℝ) (k : ℕ) where
  range : RangeCondition R α
  W : M.Even ≃L[ℝ] M.Even
  S : M.Even → N.Even
  affine : ∀ z, EqOn (M.function (W z)) (CapillaryLp.lift (M.function z)) (disk n R)
  smooth : ContDiff ℝ ∞ S
  symmetric : ∀ z u, C2 R u → EqOn (M.function z) u (disk n R) →
    EqOn (N.function (S z)) (sigma k (CapillaryLp.lift u)) (disk n R)

theorem operators_nonempty (M : HolderModel n R α 4 ℝ) (N : HolderModel n R α 2 ℝ)
    (k : ℕ) (hr : RangeCondition R α) : Nonempty (Operators M N k) := by
  obtain ⟨S,hs,he⟩ := holder_sigma M N hr k
  obtain ⟨W,hW⟩ := M.multiply hr (u:=w) (fun _ _ => w_smooth.contDiffAt)
    (fun x _ => w_pos x) (fun x _ => w_neg x)
  exact ⟨hr,W,S,hW,hs,he⟩

namespace HolderModel

theorem joint (M : HolderModel n R α m ℝ) (ha : 0 < α) :
    Continuous (fun t : M.Even × disk n R => M.function t.1 t.2) := by
  simp only [← M.atPoint_apply,atPoint,ContinuousLinearMap.comp_apply]
  exact ((HolderSpace.continuous_evalCLM ha).comp continuous_snd).clm_apply
    ((M.store ∘L M.evenSpace.subtypeL).continuous.comp continuous_fst)

theorem joint_second (M : HolderModel n R α m ℝ) (ha : 0 < α) :
    Continuous (fun t : M.Even × disk n R => M.second t.1 t.2) := by
  simp only [← M.secondAt_apply,secondAt,ContinuousLinearMap.comp_apply]
  exact ((HolderSpace.continuous_evalCLM ha).comp continuous_snd).clm_apply
    ((M.snd ∘L M.evenSpace.subtypeL).continuous.comp continuous_fst)

end HolderModel

namespace Operators

variable (O : Operators M N k) {z : M.Even}

def form (z : M.Even) (x b : E n) := M.second (O.W z) x b b / w x

theorem affine_eq (he : EqOn (M.function z) u (disk n R)) :
    EqOn (M.function (O.W z)) (CapillaryLp.lift u) (disk n R) :=
  fun x hx => (O.affine z hx).trans (congrArg (w x * ·) (he hx))

theorem second_eq (he : EqOn (M.function z) u (disk n R)) (hu : C2 R u) :
    EqOn (M.second (O.W z)) (D2 (CapillaryLp.lift u)) (disk n R) :=
  M.second_eq O.range.pos (by decide) (O.affine_eq he) fun x hx => (w_cd2 x).mul (hu x hx)

theorem form_eq (he : EqOn (M.function z) u (disk n R)) (hu : C2 R u)
    (hx : x ∈ disk n R) (b : E n) : O.form z x b = tau u x b b := by
  rw [form,O.second_eq he hu hx,tau_eq (hu _ hx)]

theorem continuous_form :
    Continuous (fun t : M.Even × disk n R × E n => O.form t.1 t.2.1 t.2.2) := by
  have hh := (M.joint_second O.range.low).comp
    ((O.W.continuous.comp (continuous_fst (Y:=↥(disk n R) × E n))).prodMk continuous_snd.fst)
  exact ((hh.clm_apply continuous_snd.snd).clm_apply continuous_snd.snd).div
    (w_smooth.continuous.comp (continuous_subtypeVal.comp continuous_snd.fst))
    (fun _ => (w_pos _).ne')

end Operators

end CapillaryLp.DiskSpace

end

/-! ## Openness and boundedness of the set in Section 6 -/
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

namespace Operators

variable {O : Operators M N k} {z : M.Even}

omit [NormedSpace ℝ X] in
theorem open_all {I : Type} [TopologicalSpace I] [CompactSpace I]
    {f : X × I → ℝ} (hf : Continuous f) (c : ℝ) :
    IsOpen {v : X | ∀ i, c < f (v,i)} := by
  have he : {v : X | ∀ i, c < f (v,i)}ᶜ = Prod.fst '' {z : X × I | f z ≤ c} := by
    ext z
    simp [Set.image,Prod.exists]
  rw [← isClosed_compl_iff,he]
  exact isClosedMap_fst_of_compactSpace _ (isClosed_le hf continuous_const)

variable (O)

/-- The set `𝒪` of Section 6. The test for positivity is homogeneous in the direction. -/
def domain (C c δ : ℝ) : Set M.Even :=
  {z | ‖z‖ < C ∧ (∀ x : disk n R, c < 2*M.function z x) ∧
    (∀ y : disk n R × sphere (0:E n) 1, 0 < O.form z y.1 y.2) ∧
    ∀ x : disk n R, δ < N.function (O.S z) x}

theorem domain_open : IsOpen (O.domain C c δ) := by
  have hf : Continuous (fun t : M.Even × disk n R × sphere (0:E n) 1 =>
      O.form t.1 t.2.1 t.2.2) :=
    O.continuous_form.comp (f:=fun t : M.Even × disk n R × sphere (0:E n) 1 =>
      (t.1,t.2.1,t.2.2.val)) (by fun_prop)
  have hs : Continuous (fun t : M.Even × disk n R => N.function (O.S t.1) t.2) :=
    (N.joint O.range.low).comp (f:=fun t : M.Even × disk n R => (O.S t.1,t.2))
      ((O.smooth.continuous.comp continuous_fst).prodMk continuous_snd)
  exact (isOpen_lt (continuous_norm (E:=M.Even)) (continuous_const (y:=C))).inter
    ((open_all ((continuous_const (y:=(2:ℝ))).mul (M.joint O.range.low)) c).inter
      ((open_all hf 0).inter (open_all hs δ)))

theorem domain_bounded : Bornology.IsBounded (O.domain C c δ) :=
  (isBounded_ball (x:=(0:M.Even)) (r:=C)).subset fun _ hz => mem_ball_zero_iff.mpr hz.1

theorem form_scale (z : M.Even) (x b : E n) (r : ℝ) :
    O.form z x (r • b) = r^2 * O.form z x b := by
  rw [form,form,map_smul,map_smul]
  change r * (r * M.second (O.W z) x b b) / _ = _
  ring

variable {O}

theorem form_pos (hz : z ∈ O.domain C c δ) (hx : x ∈ disk n R) (hb : b ≠ 0) :
    0 < O.form z x b := by
  have hn := norm_pos_iff.mpr hb
  have h := hz.2.2.1 (⟨x,hx⟩,⟨‖b‖⁻¹ • b,by
    simp only [mem_sphere,dist_zero_right,norm_smul,Real.norm_eq_abs,abs_inv,abs_norm,
      inv_mul_cancel₀ hn.ne']⟩)
  change 0 < O.form z x (‖b‖⁻¹ • b) at h
  rw [form_scale] at h
  exact pos_of_mul_pos_right h (sq_nonneg _)

end Operators

end CapillaryLp.DiskSpace

end

/-! ## The estimates on the closure of the open set -/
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

namespace Operators

variable {O : Operators M N k} {z : M.Even}

theorem continuous_at_form (O : Operators M N k) (hx : x ∈ disk n R) (b : E n) :
    Continuous (fun z => O.form z x b) :=
  O.continuous_form.comp (f:=fun z => (z,(⟨x,hx⟩ : disk n R),b))
    (continuous_id.prodMk continuous_const)

theorem closed_bounds (hz : z ∈ closure (O.domain C c δ)) :
    ‖z‖ ≤ C ∧ ∀ x ∈ disk n R, c ≤ 2*M.function z x ∧
      (∀ b, 0 ≤ O.form z x b) ∧ δ ≤ N.function (O.S z) x := by
  refine ⟨closure_minimal (fun y (hy : y ∈ O.domain C c δ) => hy.1.le) (isClosed_le continuous_norm continuous_const)
    hz,fun x hx => ?_⟩
  have hc : Continuous (fun z => M.function z x) := by
    exact (M.atPoint ⟨x,hx⟩).continuous.congr fun v => M.atPoint_apply _ _
  have hs : Continuous (fun z => N.function (O.S z) x) := by
    simpa only [Function.comp_def,atPoint_apply] using
      (N.atPoint ⟨x,hx⟩).continuous.comp O.smooth.continuous
  refine ⟨closure_minimal (fun y (hy : y ∈ O.domain C c δ) => (hy.2.1 ⟨x,hx⟩).le)
    (isClosed_le continuous_const (continuous_const.mul hc)) hz,fun b => ?_,
    closure_minimal (fun y (hy : y ∈ O.domain C c δ) => (hy.2.2.2 ⟨x,hx⟩).le) (isClosed_le continuous_const hs) hz⟩
  by_cases hb : b = 0
  · simp [form,hb]
  exact closure_minimal (fun y (hy : y ∈ O.domain C c δ) => (form_pos hy hx hb).le)
    (isClosed_le continuous_const (O.continuous_at_form hx b)) hz

theorem closed_values (hz : z ∈ closure (O.domain C c δ))
    (he : EqOn (M.function z) u (disk n R)) (hu : C2 R u) :
    ∀ x ∈ disk n R, c ≤ 2*u x ∧ (∀ b, 0 ≤ tau u x b b) ∧
      δ ≤ sigma k (CapillaryLp.lift u) x := by
  intro x hx
  obtain ⟨h,hf,hs⟩ := (closed_bounds hz).2 x hx
  rw [he hx] at h
  rw [O.symmetric z u hu he hx] at hs
  exact ⟨h,fun b => (O.form_eq he hu hx b) ▸ hf b,hs⟩

theorem domain_intro (he : EqOn (M.function z) u (disk n R)) (hu : C2 R u)
    (hn : ‖z‖ < C) (h : ∀ x ∈ disk n R, c < 2*u x ∧ (tauMat u x).PosDef ∧
      δ < sigma k (CapillaryLp.lift u) x) : z ∈ O.domain C c δ := by
  refine ⟨hn,fun x => by rw [he x.2]; exact (h x x.2).1,fun ⟨x,b⟩ => ?_,fun x => ?_⟩
  · have hb : b.val ≠ 0 := by
      intro h
      have hh := b.2
      simp [h] at hh
    have hd := (h x x.2).2.1
    rw [tauMat_eq (hu _ x.2)] at hd
    have ha := hd.dotProduct_mulVec_pos (x:=b.val.ofLp) (by simpa)
    rw [O.form_eq he hu x.2,tau_eq (hu _ x.2),div_eq_inv_mul]
    simpa only [star_trivial,Matrix.smul_mulVec,dotProduct_smul,smul_eq_mul,
      Hess_pair (u:=CapillaryLp.lift u) (x:=x.val) ((w_cd2 x.val).mul (hu x.val x.2))] using ha
  rw [O.symmetric z u hu he x.2]
  exact (h _ x.2).2.2

end Operators

end CapillaryLp.DiskSpace

end

/-! ## Zeros of the interior and boundary equations on the closure -/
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

namespace Operators

variable {O : Operators M N k} {z : M.Even}

variable (O)

def zero (q : ℝ) (φ : E n → ℝ) (z : M.Even) : Prop :=
  (∀ x ∈ disk n R, N.function (O.S z) x = M.function z x ^ (q-1) * φ x) ∧
  ∀ x, ‖x‖ = R → M.gradient z x (mu R x) = R⁻¹ * M.function z x

variable {M' : HolderModel n (Real.tan θ) α 4 ℝ} {N' : HolderModel n (Real.tan θ) α 2 ℝ}
  {O' : Operators M' N' k} {z' : M'.Even}

theorem zero_iff (hkn : k ≤ n) (hu : C2 (Real.tan θ) u)
    (he : EqOn (M'.function z') u (disk n (Real.tan θ))) :
    O'.zero q φ z' ↔ SphericalEquation θ k q φ u := by
  have hh (x : E n) (hx : x ∈ disk n (Real.tan θ)) :
      N'.function (O'.S z') x = Matrix.eigenEsymm (raised (gMat x) (tauMat u x))
        (raised_symm _ (tauMat_symm (hu x hx))) k := by
    rw [O'.symmetric z' u hu he hx]
    have hc : ContDiffAt ℝ 2 (CapillaryLp.lift u) x := (w_cd2 x).mul (hu x hx)
    simpa only [support_lift] using (sigma_eigen hc hkn).symm
  have hg (x : E n) (hx : ‖x‖ = Real.tan θ) :=
    M'.grad_eq O'.range.pos (by decide) he hu (mem_disk.mpr hx.le)
  have hc : (Real.tan θ)⁻¹ = Real.cot θ := by
    rw [Real.cot_eq_cos_div_sin,Real.tan_eq_sin_div_cos,inv_div]
  constructor
  · intro h
    refine ⟨hu,fun x hx => ?_,fun x hx => ?_⟩
    · rw [← hh x hx,h.1 x hx,he hx]
    rw [← hg x hx,h.2 x hx,he (mem_disk.mpr hx.le),hc]
  intro h
  constructor
  · intro x hx
    rw [hh x hx,h.equation x hx,he hx]
  intro x hx
  rw [hg x hx,h.robin x hx,he (mem_disk.mpr hx.le),hc]

theorem closed_weak (hc : 0 < c) (hkn : k ≤ n)
    (hz : z' ∈ closure (O'.domain C c δ)) (hz' : O'.zero q φ z') :
    ∃ u, EqOn (M'.function z') u (disk n (Real.tan θ)) ∧ WeakSupport θ k q φ u := by
  obtain ⟨u,hu,he,_⟩ := (M'.function_reg z').extension O'.range.pos O'.range.low
  have h4 : C4 (Real.tan θ) u := fun _ _ => hu.contDiffAt
  have hv := closed_values hz he.symm h4.c3.c2
  refine ⟨u,he.symm,h4,fun x hx => ?_,fun x hx => ?_,fun x hx => (hv x hx).2.1,
    (zero_iff hkn h4.c3.c2 he.symm).mp hz'⟩
  · linarith [(hv x hx).1]
  rw [he (show -x ∈ disk n (Real.tan θ) by simpa using hx),he hx,M'.parity z' x hx]

end Operators

end CapillaryLp.DiskSpace

end

/-! ## The uniform choice of the constants in the open set -/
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

namespace Operators

variable {O : Operators M N k} {z : M.Even}

variable {M' : HolderModel n (Real.tan θ) α 4 ℝ} {N' : HolderModel n (Real.tan θ) α 2 ℝ}
  {O' : Operators M' N' k} {z' : M'.Even} {r : ℝ}

structure Margin (M : HolderModel n (Real.tan θ) α 4 ℝ) (k : ℕ) (p : ℝ)
    (φ : E n → ℝ) (C c δ : ℝ) : Prop where
  bound : 0 < C
  lower : 0 < c
  gap : 0 < δ
  threshold_eq : IsLeast (threshold k p φ c '' (Icc 1 p ×ˢ disk n (Real.tan θ))) (2*δ)
  estimate : ∀ q ∈ Icc 1 p, ∀ u, WeakSupport θ k q (psi k p φ q) u →
    (∀ z, EqOn (M.function z) u (disk n (Real.tan θ)) → ‖z‖ ≤ C) ∧
    ∀ x ∈ disk n (Real.tan θ), c < 2*u x ∧ (tauMat u x).PosDef ∧
      δ < sigma k (CapillaryLp.lift u) x

theorem margin_exists (M' : HolderModel n (Real.tan θ) α 4 ℝ)
    (hk : 1 ≤ k) (hkn : k < n) (hp : 1 < p) (hpk : p < k+1)
    (hθ : Acute θ) (hφ : Admissible θ k p φ) (hr : RangeCondition (Real.tan θ) α) :
    ∃ C c δ, Margin M' k p φ C c δ := by
  obtain ⟨c,δ,B,hc,hδ,_,hl,h⟩ := section_6_margin hk hkn hp hpk hθ hφ
  obtain ⟨C,hC,hb⟩ := M'.norm_bound hr B
  refine ⟨C,c,δ,hC,hc,hδ,hl,fun q hq u hu => ?_⟩
  obtain ⟨hd,hv⟩ := h q hq u hu
  exact ⟨fun z hz => (hb z ((hd α hr.high.le).congr hz.symm)).le,hv⟩

theorem Margin.mem (h : Margin M' k p φ C c δ) (hr : C < r)
    (hq : q ∈ Icc 1 p) (hu : WeakSupport θ k q (psi k p φ q) u)
    (he : EqOn (M'.function z') u (disk n (Real.tan θ))) :
    z' ∈ O'.domain r c δ := by
  obtain ⟨hb,hv⟩ := h.estimate q hq u hu
  exact domain_intro he hu.regular.c3.c2 ((hb _ he).trans_lt hr) hv

theorem Margin.interior (h : Margin M' k p φ C c δ) (hr : C < r) (hkn : k ≤ n)
    (hq : q ∈ Icc 1 p) (hz : z' ∈ closure (O'.domain r c δ))
    (hf : O'.zero q (psi k p φ q) z') : z' ∈ O'.domain r c δ := by
  obtain ⟨_,he,hu⟩ := closed_weak h.lower hkn hz hf
  exact h.mem hr hq hu he

theorem Margin.boundary (h : Margin M' k p φ C c δ) (hr : C < r) (hkn : k ≤ n)
    (hq : q ∈ Icc 1 p) (hz : z' ∈ frontier (O'.domain r c δ)) :
    ¬ O'.zero q (psi k p φ q) z' := by
  rw [frontier,O'.domain_open.interior_eq] at hz
  exact fun hf => hz.2 (h.interior hr hkn hq hz.1 hf)

end Operators

end CapillaryLp.DiskSpace

end

/-! ## The unique zero in the closure for every exponent in the interval -/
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

namespace Operators

variable {O : Operators M N k} {z : M.Even}

variable {M' : HolderModel n (Real.tan θ) α 4 ℝ} {N' : HolderModel n (Real.tan θ) α 2 ℝ}
  {O' : Operators M' N' k} {z' : M'.Even} {r : ℝ}

theorem solution_weak (hθ : Acute θ) (hkn : k ≤ n)
    (hu : Solves (Real.tan θ) k q φ u) (hs : Smooth (Real.tan θ) u)
    (he : EvenOn (Real.tan θ) u) : WeakSupport θ k q φ (support u) := by
  refine ⟨fun _ hx => (smooth_support hs _ hx).of_le (by simp),support_pos hu.pos,
    fun x hx => by rw [support,support,w_neg,he _ hx],fun x hx b => ?_,?_⟩
  · rw [tau_support (hu.cap.reg x hx)]
    refine div_nonneg ?_ (w_pos _).le
    by_cases hb : b = 0
    · simp [hb]
    exact (hu.cap.pos _ hx b hb).le
  simpa only [sphericalSupport,affineSupport_point] using (hu.geometric hθ hkn hs he).spherical

theorem Margin.unique (h : Margin M' k p φ C c δ) (hr : C < r)
    (hk : 1 ≤ k) (hkn : k < n) (hp : 1 < p) (hpk : p < k+1)
    (hθ : Acute θ) (hφ : Admissible θ k p φ) (hq : q ∈ Icc 1 p) (O' : Operators M' N' k) :
    ∃! z, z ∈ closure (O'.domain r c δ) ∧ O'.zero q (psi k p φ q) z := by
  have ha := hφ.power hk hp.le hq.1
  have hqk := hq.2.trans_lt hpk
  obtain ⟨u,hs,he,hu⟩ := existence hθ.tan_pos hk hkn hq.1 hqk ha.smooth ha.pos ha.even (ha.datum hθ)
  have hd : Smooth (Real.tan θ) u := fun _ _ => hs.contDiffAt
  have hw := solution_weak hθ hkn.le hu hd he
  obtain ⟨z,hz⟩ := M'.of_even O'.range.low
    (regular_smooth O'.range.high.le (smooth_support hd) 4) hw.parity
  refine ⟨z,⟨subset_closure (h.mem hr hq hw hz),
    (zero_iff hkn.le hw.regular.c3.c2 hz).mpr hw.prescribed⟩,?_⟩
  rintro y ⟨hy,hf⟩
  obtain ⟨v,hv,hw'⟩ := closed_weak h.lower hkn.le hy hf
  have hsol := hw'.solves hθ hk hkn hq.1 ha
  have heq := hsol.unique_even hu hθ.tan_pos hk hkn hq.1 hqk hw'.lift_even he
  refine M'.ext_even hθ.tan_pos (hv.trans (EqOn.trans ?_ hz.symm))
  intro x hx
  exact (congrFun (support_lift v) x).symm.trans (congrArg (· / w x) (heq hx))

end Operators

end CapillaryLp.DiskSpace

end

/-! ## The principal symbol in the coordinates of the cap -/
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

variable {A : Mat n} {B : ℝ}

def jetValue (k : ℕ) (x : E n) (A : Mat n) :=
  sigmaFactor k x * md k A (Hess w x)

theorem jetValue_hess (k : ℕ) (u : E n → ℝ) (x : E n) :
    jetValue k x (Hess u x) = sigma k u x := by
  rw [jetValue,sigmaFactor,sigma,area,mixedHess,det_Hess_w,div_inv_eq_mul]
  ring

def jetSymbol (k : ℕ) (x : E n) (A : Mat n) : DualMat n :=
  w x • sigmaFactor k x • principalMD k (A,Hess w x)

theorem jetSymbol_apply (hk : k ≤ n) (x : E n) (A D : Mat n) :
    jetSymbol k x A D = w x * (sigmaFactor k x * ((k:ℝ) * slot k A (Hess w x) D)) := by
  change w x * (sigmaFactor k x * fderiv ℝ (fun Z => md k Z (Hess w x)) A D) = _
  rw [D_md_left hk]

/-- At fixed value and first derivative of the support, the change in the affine
Hessian is `w x • D` for a change `D` of the spherical support's Euclidean Hessian. -/
theorem jetSymbol_hasFDerivAt (k : ℕ) (x : E n) (A : Mat n) (t : ℝ) :
    HasFDerivAt (fun D : Mat n => jetValue k x (A + w x • D) - t)
      (jetSymbol k x A) 0 := by
  have hd : HasFDerivAt (fun D : Mat n => A + w x • D)
      (w x • (ContinuousLinearMap.id ℝ (Mat n))) 0 :=
    ((hasFDerivAt_id (𝕜:=ℝ) (0:Mat n)).const_smul (w x)).const_add A
  have hc : ContDiffAt ℝ ∞ (fun Z => md k Z (Hess w x)) (A + w x • (0:Mat n)) :=
    md_cd contDiffAt_id contDiffAt_const k
  have h := ((((hc.differentiableAt (by simp)).hasFDerivAt.comp (0:Mat n) hd).const_smul
    (sigmaFactor k x)).sub_const t)
  have he : sigmaFactor k x • (fderiv ℝ (fun Z => md k Z (Hess w x)) (A + w x • (0:Mat n))).comp
      (w x • (ContinuousLinearMap.id ℝ (Mat n))) = jetSymbol k x A := by
    ext D
    simp [jetSymbol,principalMD,mul_left_comm]
  rw [← he]
  exact h

theorem jetSymbol_pos (hk : 1 ≤ k) (hkn : k < n)
    (ha : A.PosSemidef) (hv : 0 < jetValue k x A) (hb : b ≠ 0) :
    0 < jetSymbol k x A (CapillaryLp.outer b b) := by
  have hp := sigmaFactor_pos hkn.le x
  have hm := pos_of_mul_pos_right hv hp.le
  rw [jetSymbol_apply hkn.le]
  exact mul_pos (w_pos _) (mul_pos hp (mul_pos (by positivity)
    (slot_pos_weak hk hkn ha (Hess_w_pos x) hm hb)))

end CapillaryLp.DiskSpace

end

/-! ## Uniform ellipticity on a bounded set of second derivatives -/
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

variable {A : Mat n} {B : ℝ}

def jetSet (n : ℕ) (R : ℝ) (k : ℕ) (B δ : ℝ) :=
  {z : disk n R × Mat n | ‖z.2‖ ≤ B ∧ z.2.PosSemidef ∧ δ ≤ jetValue k z.1 z.2}

theorem jetSet_compact (n : ℕ) (R : ℝ) (k : ℕ) (B δ : ℝ) :
    IsCompact (jetSet n R k B δ) := by
  have hw₀ : Continuous (fun x : disk n R => Hess w x.val) :=
    continuousOn_iff_continuous_domRestrict.mp (w_reg n R).Hess_cont
  have hw := hw₀.comp (continuous_fst (Y:=Mat n))
  have hm : Continuous (fun z : Mat n × Mat n => md k z.1 z.2) :=
    continuous_iff_continuousAt.mpr fun p => (md_pair_cd k p).continuousAt
  have ha : Continuous (fun z : disk n R × Mat n => z.1.val) :=
    continuous_subtypeVal.comp (continuous_fst (X:=↥(disk n R)) (Y:=Mat n))
  have hpair := (continuous_snd (X:=↥(disk n R)) (Y:=Mat n)).prodMk hw
  have hc := ((sigmaFactor_cd n k).continuous.comp ha).mul (hm.comp hpair)
  simp only [Function.comp_def] at hc
  have hc' : Continuous (fun z : disk n R × Mat n => jetValue k z.1 z.2) := by
    unfold jetValue
    exact hc
  have hh : IsClosed {z : disk n R × Mat n | z.2.PosSemidef ∧ δ ≤ jetValue k z.1 z.2} :=
    (isClosed_setOfPred_posSemidef.preimage continuous_snd).inter
      (isClosed_le continuous_const hc')
  rw [show jetSet n R k B δ = (univ ×ˢ closedBall (0:Mat n) B) ∩
      {z : disk n R × Mat n | z.2.PosSemidef ∧ δ ≤ jetValue k z.1 z.2} by
    ext z; simp [jetSet]]
  exact (isCompact_univ.prod (isCompact_closedBall _ _)).inter_right hh

private theorem continuous_scale {T U : Type} [TopologicalSpace T] [NormedAddCommGroup U]
    [NormedSpace ℝ U] {g : T → U} {f : T → ℝ} (hf : Continuous f) (hg : Continuous g) :
    Continuous (fun a => f a • g a) := hf.smul hg

theorem jetSymbol_continuous (n : ℕ) (R : ℝ) (k : ℕ) :
    Continuous (fun z : disk n R × Mat n => jetSymbol k z.1 z.2) := by
  have hw₀ : Continuous (fun x : disk n R => Hess w x.val) :=
    continuousOn_iff_continuous_domRestrict.mp (w_reg n R).Hess_cont
  have hw := hw₀.comp (continuous_fst (Y:=Mat n))
  have ha : Continuous (fun z : disk n R × Mat n => z.1.val) :=
    continuous_subtypeVal.comp continuous_fst
  have hpair := (continuous_snd (X:=↥(disk n R)) (Y:=Mat n)).prodMk hw
  have hv := continuous_scale (U:=DualMat n) ((sigmaFactor_cd n k).continuous.comp ha)
    ((principalMD_cd k n).continuous.comp hpair)
  have hc := continuous_scale (U:=DualMat n) (w_smooth.continuous.comp ha) hv
  simp only [Function.comp_def] at hc
  unfold jetSymbol
  exact hc

def EllipticBounds (l L : ℝ) (A : DualMat n) : Prop :=
  (∀ a, l * ‖a‖^2 ≤ form (principal n A) a a) ∧
  ∀ a b, |form (principal n A) a b| ≤ L * ‖b‖ * ‖a‖

theorem uniform_symbol (hk : 1 ≤ k) (hkn : k < n) (hδ : 0 < δ) (R B : ℝ) :
    ∃ l L, 0 < l ∧ l ≤ L ∧ ∀ z ∈ jetSet n R k B δ,
      EllipticBounds l L (jetSymbol k z.1 z.2) := by
  obtain ⟨l,L,hl,hL,h⟩ := compact_elliptic
    ((jetSet_compact n R k B δ).image (jetSymbol_continuous n R k)) (by
      rintro _ ⟨z,hz,rfl⟩ b hb
      exact jetSymbol_pos hk hkn hz.2.1 (hδ.trans_le hz.2.2) hb)
  exact ⟨l,L,hl,hL,fun z hz => h _ (mem_image_of_mem _ hz)⟩

end CapillaryLp.DiskSpace

end

/-! ## The uniform ellipticity of the interior equation on the closure -/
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

variable {A : Mat n} {B : ℝ}

namespace Operators

variable {O : Operators M N k} {z : M.Even}

private def opSize (L : X →L[ℝ] Y) := ‖L‖

def hessianBound (O : Operators M N k) (C : ℝ) :=
  opSize (X:=Bil n) (Y:=Mat n) (matOf n) * (‖M.snd‖ * (‖O.W.toContinuousLinearMap‖ * C))

theorem hessian_le (hz : z ∈ closure (O.domain C c δ)) (hx : x ∈ disk n R) :
    ‖matrixField M (O.W z) x‖ ≤ O.hessianBound C := by
  have hh : ‖O.W z‖ ≤ ‖O.W.toContinuousLinearMap‖ * C :=
    (O.W.toContinuousLinearMap.le_opNorm z).trans (mul_le_mul_of_nonneg_left
      (closed_bounds hz).1 (norm_nonneg _))
  have hd : ‖M.second (O.W z) x‖ ≤ ‖M.snd‖ * (‖O.W.toContinuousLinearMap‖ * C) :=
    (raw_bound _ hx).trans ((M.snd.le_opNorm _).trans (mul_le_mul_of_nonneg_left hh
      (norm_nonneg _)))
  unfold hessianBound opSize
  exact ((matOf n).le_opNorm _).trans (mul_le_mul_of_nonneg_left hd
    (by exact (matOf n).opNorm_nonneg))

theorem closed_jet (hz : z ∈ closure (O.domain C c δ)) (x : disk n R) :
    (x,matrixField M (O.W z) x) ∈ jetSet n R k (O.hessianBound C) δ := by
  obtain ⟨u,hu,_,_,he⟩ := M.representative O.range (by decide) z
  have hv : C2 R (CapillaryLp.lift u) := fun y hy => (w_cd2 y).mul (hu _ hy)
  refine ⟨hessian_le hz x.2,?_⟩
  have hc := closed_values hz he hu x x.2
  rw [matrixField_eq M O.range.pos (O.affine_eq he) hv x.2]
  refine ⟨psd_form (isHermitian_hessianMatrix (hv x x.2)) (fun b => ?_),?_⟩
  · have hh := hc.2.1 b
    rw [tau_eq (hu _ x.2)] at hh
    rw [form_Hess (hv _ x.2)]
    rw [← zero_div (w x.val),div_le_div_iff_of_pos_right (w_pos x.val)] at hh
    exact hh
  rw [jetValue_hess]
  exact hc.2.2

set_option maxHeartbeats 600000 in
theorem uniform_elliptic (O : Operators M N k) (hk : 1 ≤ k) (hkn : k < n)
    (hδ : 0 < δ) (C c : ℝ) :
    ∃ l L, 0 < l ∧ l ≤ L ∧ ∀ z ∈ closure (O.domain C c δ),
      ∀ u, C2 R u → EqOn (M.function z) u (disk n R) →
      ∀ x ∈ disk n R, EllipticBounds l L (jetSymbol k x (Hess (CapillaryLp.lift u) x)) := by
  obtain ⟨l,L,hl,hL,h⟩ := uniform_symbol hk hkn hδ R (O.hessianBound C)
  refine ⟨l,L,hl,hL,fun z hz u hu he x hx => ?_⟩
  have hv : C2 R (CapillaryLp.lift u) := fun y hy => (w_cd2 y).mul (hu _ hy)
  rw [← matrixField_eq M O.range.pos (O.affine_eq he) hv hx]
  have hj := h _ (closed_jet hz ⟨x,hx⟩)
  exact hj

end Operators

end CapillaryLp.DiskSpace

end
