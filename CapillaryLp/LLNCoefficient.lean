import CapillaryLp.LLNPrincipal

/-! # Compactness of the principal coefficients in the stereographic ball -/

noncomputable section

open Set Metric Filter Topology TauCeti
open scoped NNReal RealInnerProductSpace ContDiff Matrix.Norms.Elementwise

namespace CapillaryLp.DiskSpace.LLN

open Wide

variable {n k : ℕ} {R θ δ : ℝ} {α : ℝ≥0}

abbrev coefficientModel (n : ℕ) (R : ℝ) (α : ℝ≥0) :=
  @HolderModel.build n R α 1 (DualMat n) _ _ (by exact FiniteDimensional.completeSpace ℝ (DualMat n))

abbrev Coeff (n : ℕ) (R : ℝ) (α : ℝ≥0) :=
  (coefficientModel n R α).Carrier

/-- The even projection leaves every principal coefficient of the equation unchanged. -/
def coeff (a : Coeff n R α) (x : E n) :=
  (1/2:ℝ) • (raw ((coefficientModel n R α).store a) x +
    raw ((coefficientModel n R α).store a) (-x))

theorem coeff_even (a : Coeff n R α) (x : E n) : coeff a (-x) = coeff a x := by
  simp only [coeff,neg_neg,add_comm]

private theorem regular_reflect {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {f : E n → X} (hf : Regular R α 1 f) : Regular R α 1 (fun x => f (-x)) := by
  have hl : LipschitzOnWith 1 (fun x : E n => -x) (disk n R) :=
    (isometry_neg (G:=E n)).lipschitzWith.lipschitzOnWith
  have hm : MapsTo (fun x : E n => -x) (disk n R) (disk n R) := fun _ hx => by simpa using hx
  obtain ⟨hb,D,hD,hd⟩ := hf
  let T : E n →L[ℝ] E n := -ContinuousLinearMap.id ℝ _
  have ht (x : E n) : HasFDerivWithinAt (fun x : E n => -x) T (disk n R) x :=
    (hasFDerivAt_id x).neg.hasFDerivWithinAt
  have hr : Regular R α 0 (fun x => D (-x)) := hD.holds.pre hl hm
  refine ⟨hb.pre hl hm,_,hr.linear ((ContinuousLinearMap.compL ℝ (E n) (E n) X).flip T),?_⟩
  exact fun x hx => (hd _ (hm hx)).comp x (ht x) hm

theorem coeff_reg (a : Coeff n R α) : Regular R α 1 (coeff a) := by
  have h := (coefficientModel n R α).reg a
  exact (h.add (regular_reflect h)).linear ((1/2:ℝ) • ContinuousLinearMap.id ℝ (DualMat n))

def coeff_eval (x : E n) (hx : x ∈ disk n R) : Coeff n R α →L[ℝ] DualMat n :=
  let M := coefficientModel n R α
  ((1/2:ℝ) • ContinuousLinearMap.id ℝ (DualMat n)) ∘L ((HolderSpace.evalCLM (⟨x,hx⟩ : disk n R) ∘L M.store) +
    (HolderSpace.evalCLM (⟨-x,by simpa using hx⟩ : disk n R) ∘L M.store))

theorem coeff_eval_apply (x : E n) (hx : x ∈ disk n R) (a : Coeff n R α) :
    coeff_eval x hx a = coeff a x := by
  let M := coefficientModel n R α
  have he (y : E n) (hy : y ∈ disk n R) :
      HolderSpace.evalCLM (⟨y,hy⟩ : disk n R) (M.store a) = raw (M.store a) y :=
    (raw_coe _ ⟨y,hy⟩).symm
  change (1/2:ℝ) • (HolderSpace.evalCLM (⟨x,hx⟩ : disk n R) (M.store a) +
    HolderSpace.evalCLM (⟨-x,by simpa using hx⟩ : disk n R) (M.store a)) = _
  rw [he,he]
  rfl

theorem coeff_continuous (x : E n) (hx : x ∈ disk n R) :
    Continuous (fun a : Coeff n R α => coeff a x) := by
  simp_rw [← coeff_eval_apply x hx]
  exact (coeff_eval x hx).continuous

section Compact

variable {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [TopologicalSpace Y]
    {U : Set Y}

/-- On a compact set of Hölder functions, point evaluations determine the topology. -/
private theorem continuous_of_eval (M : HolderModel n R α 1 X)
    (hR : 0 < R) (f : Y → M.Carrier) (hc : IsCompact (closure (f '' U)))
    (he : ∀ x : disk n R, Continuous (fun t : U => raw (M.store (f t.val)) x)) :
    ContinuousOn f U := by
  let K := closure (f '' U)
  let _ : CompactSpace K := isCompact_iff_compactSpace.mp hc
  let E₁ (u : K) (x : disk n R) := HolderSpace.evalCLM x (M.store u.val)
  have hec : Continuous E₁ := continuous_pi fun x =>
    (HolderSpace.evalCLM x).continuous.comp (M.store.continuous.comp continuous_subtypeVal)
  have hei : Function.Injective E₁ := by
    intro u v huv
    exact Subtype.ext (M.inj hR (HolderSpace.ext fun x => congrFun huv x))
  let F (t : U) : K := ⟨f t.val,subset_closure (mem_image_of_mem f t.property)⟩
  have hf : Continuous F := by
    apply (hec.isClosedEmbedding hei).isEmbedding.continuous_iff.mpr
    apply continuous_pi
    intro x
    have hh := he x
    simp only [raw_coe] at hh
    exact hh
  exact continuousOn_iff_continuous_domRestrict.mpr (continuous_subtypeVal.comp hf)

private theorem parametrize [CompleteSpace X] [FiniteDimensional ℝ X]
    (hr : RangeCondition R α) (F : Y → E n → X)
    (hb : UniformRegular R α 2 (fun t : U => F t.val))
    (he : ∀ x : disk n R, Continuous (fun t : U => F t.val x)) :
    ∃ f : Y → (HolderModel.build n R α 1 X).Carrier, ContinuousOn f U ∧
      (∀ t ∈ U, EqOn (raw ((HolderModel.build n R α 1 X).store (f t))) (F t) (disk n R)) ∧
      IsCompact (closure (f '' U)) := by
  classical
  let M := HolderModel.build n R α 1 X
  choose g hg using fun t : U => M.represent hr.low (F t.val) (hb.down.regular t)
  let f (t : Y) := if ht : t ∈ U then g ⟨t,ht⟩ else 0
  have hf (t : Y) (ht : t ∈ U) : EqOn (raw (M.store (f t))) (F t) (disk n R) := by
    rw [show f t = g ⟨t,ht⟩ by simp [f,ht]]
    exact hg _
  have hc : IsCompact (closure (f '' U)) := by
    rw [image_eq_range]
    exact UniformRegular.compact_range (UniformRegular.build_total (X:=X) (m:=1) hr
      (z:=fun t : U => f t.val) (hb.lip.congr fun t => (hf _ t.property).symm))
  refine ⟨f,continuous_of_eval M hr.pos f hc ?_,hf,hc⟩
  intro x
  exact (he x).congr fun t => (hf t.val t.property x.property).symm

end Compact

private theorem elliptic_closure {l L : ℝ} {S : Set (Coeff n R α)}
    (hb : ∀ b ∈ S, ∀ x ∈ disk n R, EllipticBounds l L (coeff b x)) :
    ∀ b ∈ closure S, ∀ x ∈ disk n R, EllipticBounds l L (coeff b x) := by
  intro b hb' x hx
  have hc (v w : E n) :
      Continuous (fun a : Coeff n R α => form (principal n (coeff a x)) v w) := by
    simp_rw [← inner_act]
    exact (((action n).continuous.comp ((principal n).continuous.comp
      (coeff_continuous x hx))).clm_apply continuous_const).inner continuous_const
  constructor
  · intro v
    exact le_on_closure (fun a ha => (hb a ha x hx).1 v) continuousOn_const
      (hc v v).continuousOn hb'
  · intro v w
    exact le_on_closure (fun a ha => (hb a ha x hx).2 v w) (hc v w).abs.continuousOn
      continuousOn_const hb'

variable {M : HolderModel n (Real.tan θ) α 4 ℝ} {N : HolderModel n (Real.tan θ) α 2 ℝ}

/-- The principal coefficients form a relatively compact set in the even
first-order Hölder space. The ellipticity bounds hold on its closure. -/
theorem coefficient_exists (O : Operators M N k) (hθ : Acute θ) (hk : 1 ≤ k)
    (hkn : k < n) (hδ : 0 < δ) (C c : ℝ) :
    ∃ f : M.Even → Coeff n (radius θ) α, ContinuousOn f (closure (O.domain C c δ)) ∧
      (∀ s ∈ closure (O.domain C c δ), EqOn (coeff (f s)) (A O s) (disk n (radius θ))) ∧
      IsCompact (closure (f '' closure (O.domain C c δ))) ∧
      ∃ l L, 0 < l ∧ l ≤ L ∧ ∀ a ∈ closure (f '' closure (O.domain C c δ)),
        ∀ z ∈ disk n (radius θ), EllipticBounds l L (coeff a z) := by
  let U := closure (O.domain C c δ)
  have hr : RangeCondition (radius θ) α := ⟨radius_pos (of_acute hθ),O.range.low,O.range.high⟩
  have he (z : disk n (radius θ)) : Continuous (fun t : U => A O t.val z) :=
    (A_continuous O hθ).comp (f:=fun t : U => (t.val,z))
      (continuous_subtypeVal.prodMk continuous_const)
  obtain ⟨f,hf,hA,hc⟩ := @parametrize n (radius θ) α (DualMat n) M.Even _ _ _ U
    (by exact FiniteDimensional.completeSpace ℝ (DualMat n))
    (inferInstanceAs (FiniteDimensional ℝ (DualMat n))) hr (A O) (A_regular O hθ C c δ) he
  have hv (s : M.Even) (hs : s ∈ U) :
      EqOn (coeff (f s)) (A O s) (disk n (radius θ)) := by
    intro z hz
    unfold coeff
    rw [hA s hs hz,hA s hs (show -z ∈ disk n (radius θ) by simpa using hz),A_even O hθ s hz,
      ← two_smul ℝ,smul_smul,show (1/2:ℝ) * 2 = 1 by norm_num,one_smul]
  obtain ⟨l,L,hl,hL,hb⟩ := A_elliptic O hθ hk hkn hδ C c
  refine ⟨f,hf,hv,hc,l,L,hl,hL,elliptic_closure ?_⟩
  rintro _ ⟨s,hs,rfl⟩ z hz
  rw [hv s hs hz]
  exact hb s hs z hz

end CapillaryLp.DiskSpace.LLN
