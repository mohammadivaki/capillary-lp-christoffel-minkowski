import CapillaryLp.LLNKernelEstimate

/-! # Normalization of the homogeneous fourth-order problem -/
noncomputable section

open Set Metric Filter Topology TauCeti
open scoped NNReal RealInnerProductSpace ContDiff Matrix.Norms.Elementwise

namespace CapillaryLp.DiskSpace.LLN

open HolderModel

variable {ι : Type} {n m : ℕ} {R : ℝ} {α : ℝ≥0}
    {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]


namespace Kernel

variable {β : ℝ≥0} {F : ι → E n → X} {d t : ℝ} {u : E n → ℝ} {B : E n → DualMat n}
    {M : HolderModel n R α 4 ℝ} {G : HolderModel n R α 0 ℝ} {L : HolderModel n R α 1 ℝ}

theorem smaller {κ : Type} (h : UniformRegular R α m F) (hle : β ≤ α) (j : κ → ι) :
    UniformRegular R β m (fun i => F (j i)) := by
  induction m generalizing X with
  | zero =>
    obtain ⟨K,C,h⟩ := h.uniform
    exact ⟨_,C,fun i => ⟨(h (j i)).1.of_le_of_norm_le (h (j i)).2 hle one_pos,(h (j i)).2⟩⟩
  | succ m ih =>
    obtain ⟨⟨K,C,h⟩,D,hD,hd⟩ := h
    exact ⟨⟨_,C,fun i => ⟨(h (j i)).1.of_le_of_norm_le (h (j i)).2 hle one_pos,
      (h (j i)).2⟩⟩,_,ih hD,fun i => hd (j i)⟩

theorem Null.smul (h : Null R d t B u) (hu : C4 R u) (c : ℝ) :
    Null R d t B (c • u) := by
  have he (x : E n) (hx : x ∈ disk n R) :=
    P_smul (hu x hx) R B (fun y => d • y) t c
  constructor
  · intro x hx
    simpa only [P,Prod.smul_mk,h.interior x hx,smul_zero] using congrArg Prod.fst (he x hx)
  · intro x hx
    simpa only [P,Prod.smul_mk,h.normal x hx,smul_zero] using
      congrArg (fun z : ℝ × ℝ × ℝ => z.2.1) (he x (mem_disk.mpr hx.le))
  · intro x hx
    simpa only [P,Prod.smul_mk,h.oblique x hx,smul_zero] using
      congrArg (fun z : ℝ × ℝ × ℝ => z.2.2) (he x (mem_disk.mpr hx.le))

theorem normalize (hr : RangeCondition R α) (hb : 0 < β) (hle : β ≤ α)
    {D : M.Even →L[ℝ] Output G L} (hD : IsP B (fun x => d • x) t D)
    (hi : ¬ Function.Injective D) :
    ∃ (u : E n → ℝ) (v : (build n R β 3 ℝ).Even),
      C4 R u ∧ Regular R β 4 u ∧ EvenOn R u ∧ Null R d t B u ∧
      EqOn ((build n R β 3 ℝ).function v) u (disk n R) ∧ ‖v‖ = 1 := by
  rw [injective_iff_map_eq_zero] at hi
  push Not at hi
  obtain ⟨w,hw,hn⟩ := hi
  let f := rep M hr w
  have hc : C4 R f := rep4 hr w
  have he : EvenOn R f := rep_even hr w
  have hf : Regular R β 4 f :=
    (smaller (UniformRegular.fixed (ι:=Unit) (rep_regular hr w) hr.low) hle id).regular ()
  have hz : Null R d t B f := by
    have hh (x : E n) (hx : ‖x‖ = R) :
        (P R B (fun y => d • y) t f x).2 = 0 := by
      rw [← hD.boundary w f hc (rep_eq hr w) ⟨x,hx⟩,hw]
      simp [edge]
    refine ⟨?_,fun x hx => congrArg Prod.fst (hh x hx),fun x hx => congrArg Prod.snd (hh x hx)⟩
    intro x hx
    rw [← hD.first w f hc (rep_eq hr w) hx,hw,← G.atPoint_apply ⟨x,hx⟩]
    exact map_zero _
  let N := build n R β 3 ℝ
  obtain ⟨v,hv⟩ := N.of_even hb hf.down he
  have hv0 : v ≠ 0 := by
    intro hv₀
    apply hn
    refine M.ext_even hr.pos ((rep_eq hr w).trans (hv.symm.trans ?_))
    intro x hx
    rw [hv₀,← N.atPoint_apply ⟨x,hx⟩,← M.atPoint_apply ⟨x,hx⟩,map_zero,map_zero]
  let c := ‖v‖⁻¹
  refine ⟨c • f,c • v,fun x hx => contDiffAt_const.smul (hc _ hx),regular_smul hf c,
    fun x hx => by simp only [Pi.smul_apply,he _ hx],hz.smul hc _,?_,?_⟩
  · intro x hx
    change N.function _ x = _
    rw [← N.atPoint_apply ⟨x,hx⟩,map_smul,N.atPoint_apply]
    exact congrArg (c • ·) (hv hx)
  · rw [norm_smul,Real.norm_of_nonneg (show 0 ≤ c by unfold c; positivity)]
    exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv0)

theorem scale_bound {p : ℕ → ℝ} {U : ℕ → E n → ℝ} (hR : 0 < R)
    {v : ℕ → (build n R α 3 ℝ).Even}
    (hv : ∀ i, EqOn ((build n R α 3 ℝ).function (v i)) (U i) (disk n R))
    (h₁ : ∀ i, ‖v i‖ = 1) (h : UniformRegular R α 3 (fun i => p i • U i)) :
    ∃ B, ∀ i, p i ≤ B := by
  let N := build n R α 3 ℝ
  have hh (i : ℕ) : EqOn (N.function (p i • v i)) (p i • U i) (disk n R) := by
    intro x hx
    rw [← N.atPoint_apply ⟨x,hx⟩,map_smul,N.atPoint_apply]
    exact congrArg (p i • ·) (hv i hx)
  obtain ⟨B,hB⟩ := uniform_build_norm (X:=ℝ) (m:=3) (α:=α) (n:=n) hR
    (v:=fun i => (p i • v i).val) (h.congr fun i => (hh i).symm)
  refine ⟨B,fun i => ?_⟩
  have hn : ‖p i • v i‖ ≤ B := hB i
  rw [norm_smul,h₁,mul_one,Real.norm_eq_abs] at hn
  exact (le_abs_self _).trans hn

theorem no_sequence {s p : ℕ → ℝ} {A : ℕ → E n → DualMat n}
    {U : ℕ → E n → ℝ} {v : ℕ → (build n R α 3 ℝ).Even} {l Λ : ℝ}
    (hn : 2 ≤ n) (hr : RangeCondition R α)
    (hd : 0 < d) (hl : 0 < l) (h : Scale α s p) (ht : Tendsto p atTop atTop)
    (hs : ThirdEstimate n R α l Λ d)
    (hell : ∀ i x, x ∈ disk n R → EllipticBounds l Λ (A i x))
    (hA : UniformRegular R α 2 A)
    (hea : ∀ i x, x ∈ disk n R → A i (-x) = A i x)
    (hu : ∀ i, C4 R (U i)) (hur : ∀ i, Regular R α 4 (U i))
    (heu : ∀ i, EvenOn R (U i)) (hp : ∀ i, Null R d (s i ^ 2) (A i) (U i))
    (hv : ∀ i, EqOn ((build n R α 3 ℝ).function (v i)) (U i) (disk n R))
    (h₁ : ∀ i, ‖v i‖ = 1) : False := by
  have hU := (UniformRegular.even_bound _ hr (z:=v) (B:=1) (fun i => (h₁ i).le)).congr hv
  choose D hD hE _ using fun i => @Regular.extension n R α (DualMat n) _ _ (A i) 2
    (by exact FiniteDimensional.completeSpace ℝ (DualMat n)) (hA.regular i) hr.pos hr.low
  have hD' : ∀ i, ContDiff ℝ 2 (D i) := fun i => by simpa using hD i
  have he (i : ℕ) (x : E n) (hx : x ∈ disk n R) : D i (-x) = D i x := by
    rw [hE i (show -x ∈ disk n R by simpa using hx),hE i hx,hea i x hx]
  have hp' (i : ℕ) : Null R d (s i ^ 2) (D i) (U i) := by
    refine ⟨fun x hx => ?_,fun x hx => ?_,(hp i).oblique⟩
    · simpa only [P₁,hE i hx] using (hp i).interior x hx
    · simpa only [P₂,hE i (mem_disk.mpr hx.le)] using (hp i).normal x hx
  have hg := gain hn hr hd hl h hs
    (fun i x hx => (hE i hx).symm ▸ hell i x hx)
    (hA.congr fun i => (hE i).symm) hD' he hu hur heu hU hp'
  obtain ⟨C,hC⟩ := scale_bound hr.pos hv h₁ hg
  obtain ⟨i,hi⟩ := (ht.eventually (eventually_gt_atTop C)).exists
  exact (hC i).not_gt hi

theorem eventual_injective_of_estimate (M : HolderModel n R α 4 ℝ)
    (G : HolderModel n R α 0 ℝ) (L : HolderModel n R α 1 ℝ)
    {A : ι → E n → DualMat n} {l Λ : ℝ} (hn : 2 ≤ n) (hr : RangeCondition R α)
    (hd : 0 < d) (hl : 0 < l)
    (hA : UniformRegular R α 2 A) (he : ∀ i x, x ∈ disk n R → A i (-x) = A i x)
    (hell : ∀ i x, x ∈ disk n R → EllipticBounds l Λ (A i x))
    (hest : ∀ β ≤ α, 0 < β → ThirdEstimate n R β l Λ d) :
    ∃ t₀ > (0:ℝ), ∀ t ≥ t₀, ∀ i : ι, ∀ D : M.Even →L[ℝ] Output G L,
      IsP (A i) (fun x => d • x) t D → Function.Injective D := by
  by_contra h
  push Not at h
  let β := min α (1/32)
  have hb : 0 < β := lt_min hr.low (by norm_num)
  have hle : β ≤ α := min_le_left _ _
  have hr' : RangeCondition R β := ⟨hr.pos,hb,hle.trans_lt hr.high⟩
  choose t ht j D hD hi using fun i : ℕ => h (((i:ℝ)+1)^2) (by positivity)
  choose U v hu hur heu hp hv h₁ using fun i => normalize hr hb hle (hD i) (hi i)
  let s (i : ℕ) := Real.sqrt (t i)
  let p (i : ℕ) := s i ^ (β:ℝ)
  have h₀ (i : ℕ) : 0 < t i := lt_of_lt_of_le (by positivity) (ht i)
  have hq (i : ℕ) : s i ^ 2 = t i := Real.sq_sqrt (h₀ i).le
  have hh (i : ℕ) : (i:ℝ)+1 ≤ s i :=
    (Real.le_sqrt (by positivity) (h₀ i).le).mpr (ht i)
  have hs (i : ℕ) : 1 ≤ s i := (le_add_of_nonneg_left (Nat.cast_nonneg i)).trans (hh i)
  have ht' : Tendsto s atTop atTop :=
    tendsto_atTop_mono (fun i => (le_add_of_nonneg_right zero_le_one).trans (hh i))
      tendsto_natCast_atTop_atTop
  have hp' : Tendsto p atTop atTop :=
    (tendsto_rpow_atTop (show 0 < (β:ℝ) from hb)).comp ht'
  have hsc : Scale β s p := by
    refine ⟨hs,fun i => rfl,fun i => ?_⟩
    have ha : (β:ℝ) ≤ 1 / 32 := by exact_mod_cast (show β ≤ 1 / 32 from min_le_right _ _)
    unfold p
    rw [← Real.rpow_mul_natCast (one_pos.trans_le (hs i)).le]
    exact (Real.rpow_le_rpow_of_exponent_le (hs i) (show (β:ℝ) * (↑(32:ℕ) : ℝ) ≤ 1 by
      norm_num; linarith)).trans_eq (Real.rpow_one _)
  exact no_sequence hn hr' hd hl hsc hp' (hest β hle hb) (fun i => hell (j i))
    (smaller hA hle j) (fun i => he (j i)) hu hur heu (fun i => by rw [hq]; exact hp i) hv h₁

end Kernel

end CapillaryLp.DiskSpace.LLN
