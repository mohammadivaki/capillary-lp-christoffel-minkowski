import PaperLib.Dynamics.FixedPoints.LinearizationIndex
import PaperLib.Dynamics.FixedPoints.ProductDegree
import Mathlib.Analysis.Normed.Operator.Compact.FredholmAlternative

/-!
For a compact linear operator `K`, suppose that `I - K` is injective.
Put `L = I - (I - K)⁻¹`. We prove that the Leray–Schauder indices of `K` and
`L` on a ball about the origin have product one. The proof uses a common
Schauder approximation for the two operators and a rotation on the product space.
-/

noncomputable section

open Function Set Metric Dynamics

namespace CapillaryLp.LLN

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]

private theorem admissible_restriction {f g : X → X} {U W : Set X}
    {V : Submodule ℝ X} [FiniteDimensional ℝ V]
    (ha : IsLeraySchauderApprox f U W V g) :
    IsIterateAdmissiblePair 1 (restrictToSubmodule V g) ((Subtype.val : V → X) ⁻¹' W) := by
  let S := (Subtype.val : V → X) ⁻¹' W
  let G := restrictToSubmodule V g
  have hc : closure S ⊆ Subtype.val ⁻¹' closure W :=
    continuous_subtypeVal.closure_preimage_subset W
  have he (x : V) (hx : x ∈ closure S) : (G x : X) = g x :=
    restrictToSubmodule_coe (ha.2.2.2.2.2.2.1 x (hc hx))
  have hg : ContinuousOn G (closure S) :=
    Topology.IsInducing.subtypeVal.continuousOn_iff.mpr
      ((ha.2.2.2.2.2.1.comp continuous_subtypeVal.continuousOn hc).congr he)
  refine ⟨ha.1.preimage continuous_subtypeVal, by simpa [G, S] using hg, ?_, ?_⟩
  · intro x hx
    have hfx : G x = x := hx.1
    have hx' : x ∈ closure S := hx.2
    by_contra hn
    have hlt := ha.2.2.2.2.2.2.2 x ⟨hc hx', by rwa [ha.1.interior_eq]⟩
    rw [← he x hx', hfx] at hlt
    exact (lt_irrefl _ hlt)
  · have hb : Bornology.IsBounded S := by
      obtain ⟨C, hC⟩ := Metric.isBounded_iff.mp ha.2.1
      exact Metric.isBounded_iff.mpr ⟨C, fun _ hx _ hy ↦ hC hx hy⟩
    have hcomp := Metric.isCompact_of_isClosed_isBounded isClosed_closure hb.closure
    have hcl := (hg.prodMk continuousOn_id).preimage_isClosed_of_isClosed
      isClosed_closure (isClosed_diagonal (X := V))
    have hed : iterateFixedLocus 1 G S =
        closure S ∩ (fun x ↦ (G x, x)) ⁻¹' diagonal V := by
      ext x
      simp [and_comm, sub_eq_zero, eq_comm]
    change IsCompact (iterateFixedLocus 1 G S)
    rw [hed]
    exact hcomp.of_isClosed_subset hcl inter_subset_left

private theorem finite_index_prod {V : Submodule ℝ X} [FiniteDimensional ℝ V]
    [FiniteDimensional ℝ (V.prod V)] {f g : X → X} {W : Set X}
    (hf : ∀ x, f x ∈ V) (hg : ∀ x, g x ∈ V)
    (af : IsIterateAdmissiblePair 1 (restrictToSubmodule V f) (Subtype.val ⁻¹' W))
    (ag : IsIterateAdmissiblePair 1 (restrictToSubmodule V g) (Subtype.val ⁻¹' W))
    (ap : IsIterateAdmissiblePair 1 (restrictToSubmodule (V.prod V) (Prod.map f g))
      (Subtype.val ⁻¹' (W ×ˢ W))) :
    finiteDimFixedPointIndex (restrictToSubmodule (V.prod V) (Prod.map f g))
        (Subtype.val ⁻¹' (W ×ˢ W)) =
      finiteDimFixedPointIndex (restrictToSubmodule V f) (Subtype.val ⁻¹' W) *
      finiteDimFixedPointIndex (restrictToSubmodule V g) (Subtype.val ⁻¹' W) := by
  let e := finiteDimEuclideanEquiv V
  let d := Module.finrank ℝ V
  let a := (V.prodEquiv V).toContinuousLinearEquiv
  let b := e.prodCongr e
  let c := euclideanProdEquiv d d
  let p := (a.trans b).trans c.symm
  have ha (z : V.prod V) :
      a (restrictToSubmodule (V.prod V) (Prod.map f g) z) =
      (restrictToSubmodule V f (a z).1, restrictToSubmodule V g (a z).2) := by
    have h := restrictToSubmodule_coe (V₀ := V.prod V) (g := Prod.map f g)
      (x := z) ⟨hf z.val.1, hg z.val.2⟩
    apply Prod.ext
    · apply Subtype.ext
      rw [restrictToSubmodule_coe (hf _)]
      exact congrArg Prod.fst h
    · apply Subtype.ext
      rw [restrictToSubmodule_coe (hg _)]
      exact congrArg Prod.snd h
  have he : p ∘ restrictToSubmodule (V.prod V) (Prod.map f g) ∘ p.symm =
      euclideanProdMap (e ∘ restrictToSubmodule V f ∘ e.symm)
        (e ∘ restrictToSubmodule V g ∘ e.symm) := by
    funext x
    change c.symm (b (a (restrictToSubmodule _ _ (a.symm (b.symm (c x)))))) = _
    rw [ha, ContinuousLinearEquiv.apply_symm_apply]
    rfl
  rw [finiteDimFixedPointIndex_eq_of_cle p ap, finiteDimFixedPointIndex_eq_of_cle e af,
    finiteDimFixedPointIndex_eq_of_cle e ag, he]
  have h := PaperLib.Dynamics.fixedPointIndex_euclideanProdMap
    (af.comapHomeomorph e.toHomeomorph) (ag.comapHomeomorph e.toHomeomorph)
  simp only [fixedPointIndex_euclideanSpace_apply] at h
  exact h

private theorem ball_approximation {f g : X → X} {V : Submodule ℝ X}
    [FiniteDimensional ℝ V] {r c : ℝ} (hr : 0 < r) (hc : 0 < c)
    (hl : ∀ x, c * ‖x‖ ≤ ‖x - f x‖) (hg : ContinuousOn g (ball 0 r))
    (hm : ∀ x, g x ∈ V) (he : ∀ x ∈ ball (0 : X) r, ‖g x - f x‖ < c * (r / 2)) :
    IsLeraySchauderApprox f (ball 0 r) (ball 0 (r / 2)) V g := by
  have hpos := half_pos hr
  have hs : closure (ball (0 : X) (r / 2)) ⊆ ball 0 r := by
    rw [closure_ball _ hpos.ne']
    exact closedBall_subset_ball (half_lt_self hr)
  refine ⟨isOpen_ball, isBounded_ball, ?_, hs, inferInstance, hg.mono hs, fun x _ ↦ hm x, ?_⟩
  · rintro x ⟨_, hx⟩
    have h := hl x
    rw [hx, sub_self, norm_zero] at h
    have hx0 : x = 0 := norm_le_zero_iff.mp (nonpos_of_mul_nonpos_right h hc)
    exact hx0.symm ▸ mem_ball_self hpos
  · intro x hx
    apply (he x (hs hx.1)).trans_le
    rw [frontier_ball _ hpos.ne', mem_sphere, dist_zero_right] at hx
    simpa only [hx] using hl x

private theorem compact_ball {K : X →L[ℝ] X} (hk : IsCompactOperator K) (r : ℝ) :
    IsCompact (closure (K '' ball 0 r)) :=
  IsCompactOperator.isCompact_closure_image_ball (f := K.toLinearMap) hk r

private theorem compact_admissible_ball {K : X →L[ℝ] X} {r : ℝ}
    (hr : 0 < r) (hk : IsCompactOperator K) (hi : Injective fun x ↦ x - K x) :
    IsCompactAdmissibleOn K (ball 0 r) := by
  refine ⟨isOpen_ball, K.continuous.continuousOn, compact_ball hk r, ?_⟩
  have he : {x ∈ ball (0 : X) r | K x = x} = {0} := by
    ext x
    exact ⟨fun h ↦ (injective_sub_iff_forall_eq_zero K).mp hi x h.2,
      fun hx ↦ (show x = 0 from hx).symm ▸ ⟨mem_ball_self hr, map_zero K⟩⟩
  rw [he]
  exact isCompact_singleton

private theorem index_prod {K L : X →L[ℝ] X} {r : ℝ}
    (hr : 0 < r) (hk : IsCompactOperator K) (hl : IsCompactOperator L)
    (hi : Injective fun x ↦ x - K x) (hj : Injective fun x ↦ x - L x)
    (ha : IsCompactAdmissibleOn (Prod.map K L) (ball 0 r)) :
    leraySchauderIndex (Prod.map K L) (ball 0 r) =
      leraySchauderIndex K (ball 0 r) * leraySchauderIndex L (ball 0 r) := by
  obtain ⟨a, ha₀, hka⟩ := exists_pos_norm_le_norm_sub_of_isCompact (K := K)
    (IsCompactOperator.isCompact_closure_image_closedBall (f := K.toLinearMap) hk 1) hi
  obtain ⟨b, hb₀, hlb⟩ := exists_pos_norm_le_norm_sub_of_isCompact (K := L)
    (IsCompactOperator.isCompact_closure_image_closedBall (f := L.toLinearMap) hl 1) hj
  let c := min a b
  have hc : 0 < c := lt_min ha₀ hb₀
  have hkc (x : X) : c * ‖x‖ ≤ ‖x - K x‖ :=
    (mul_le_mul_of_nonneg_right (min_le_left _ _) (norm_nonneg _)).trans (hka x)
  have hlc (x : X) : c * ‖x‖ ≤ ‖x - L x‖ :=
    (mul_le_mul_of_nonneg_right (min_le_right _ _) (norm_nonneg _)).trans (hlb x)
  obtain ⟨V, hV, O, P, _, hO, hP, hPV, hε⟩ := exists_schauderProjection_of_isCompact
    ((compact_ball hk r).union (compact_ball hl r)) (mul_pos hc (half_pos hr))
  let : FiniteDimensional ℝ V := hV
  let : FiniteDimensional ℝ (V.prod V) := (V.prodEquiv V).symm.finiteDimensional
  have hK (x : X) (hx : x ∈ ball 0 r) : K x ∈ O :=
    hO (Or.inl (subset_closure (mem_image_of_mem K hx)))
  have hL (x : X) (hx : x ∈ ball 0 r) : L x ∈ O :=
    hO (Or.inr (subset_closure (mem_image_of_mem L hx)))
  have hPK := hP.comp K.continuous.continuousOn hK
  have hPL := hP.comp L.continuous.continuousOn hL
  have h₁ := ball_approximation hr hc hkc hPK (fun x ↦ hPV (K x)) (fun x hx ↦ hε _ (hK x hx))
  have h₂ := ball_approximation hr hc hlc hPL (fun x ↦ hPV (L x)) (fun x hx ↦ hε _ (hL x hx))
  have hball : ball (0 : X × X) r = ball 0 r ×ˢ ball 0 r := (ball_prod_same 0 0 r).symm
  have h₃ : IsLeraySchauderApprox (Prod.map K L) (ball 0 r) (ball 0 (r / 2))
      (V.prod V) (Prod.map (P ∘ K) (P ∘ L)) := by
    apply ball_approximation hr hc
    · intro z
      rw [Prod.norm_def, mul_max_of_nonneg _ _ hc.le]
      exact max_le_max (hkc z.1) (hlc z.2)
    · rw [hball]
      exact hPK.prodMap hPL
    · exact fun z ↦ ⟨hPV _, hPV _⟩
    · rw [hball]
      exact fun z hz ↦ max_lt (hε _ (hK z.1 hz.1)) (hε _ (hL z.2 hz.2))
  rw [leraySchauderIndex_eq_of_approx ha h₃,
    leraySchauderIndex_eq_of_approx (compact_admissible_ball hr hk hi) h₁,
    leraySchauderIndex_eq_of_approx (compact_admissible_ball hr hl hj) h₂]
  have hw : ball (0 : X × X) (r / 2) = ball 0 (r / 2) ×ˢ ball 0 (r / 2) :=
    (ball_prod_same 0 0 _).symm
  rw [hw] at h₃ ⊢
  exact finite_index_prod (fun x ↦ hPV (K x)) (fun x ↦ hPV (L x))
    (admissible_restriction h₁) (admissible_restriction h₂) (admissible_restriction h₃)

private theorem rotation_fixed {K L : X →L[ℝ] X}
    (hi : Injective fun x ↦ x - K x) (hL : ∀ v, L v - K (L v) = -K v)
    {c s : ℝ} (hcs : c ^ 2 + s ^ 2 = 1) {x y : X}
    (hx : c • K (c • x + s • y) = x) (hy : c • L (-s • x + c • y) = y) :
    (x, y) = (0, 0) := by
  let u := c • x + s • y
  let v := -s • x + c • y
  have he : y - K y = -(c • K v) := by
    change c • L v = y at hy
    calc
      y - K y = c • L v - K (c • L v) := by rw [hy]
      _ = c • (L v - K (L v)) := by rw [map_smul, smul_sub]
      _ = -(c • K v) := by rw [hL, smul_neg]
  have hy' : y = s • K u := by
    calc
      y = -(c • K v) + K y := sub_eq_iff_eq_add.mp he
      _ = -(c • K v) + (c ^ 2 + s ^ 2) • K y := by rw [hcs, one_smul]
      _ = s • K u := by
        simp only [u, v, map_add, map_smul]
        module
  change c • K u = x at hx
  have hu : K u = u := by
    calc
      K u = (c ^ 2 + s ^ 2) • K u := by rw [hcs, one_smul]
      _ = c • (c • K u) + s • (s • K u) := by module
      _ = u := by rw [hx, ← hy']
  have h0 := (injective_sub_iff_forall_eq_zero K).mp hi u hu
  rw [← hx, hy', h0, map_zero, smul_zero, smul_zero]

private theorem inverse_index_prod {K L : X →L[ℝ] X} {r : ℝ} (hr : 0 < r)
    (hk : IsCompactOperator K) (hl : IsCompactOperator L)
    (hi : Injective fun x ↦ x - K x) (hL : ∀ v, L v - K (L v) = -K v) :
    leraySchauderIndex K (ball 0 r) * leraySchauderIndex L (ball 0 r) = 1 := by
  have hj : Injective fun x ↦ x - L x := by
    refine (injective_sub_iff_forall_eq_zero L).mpr fun x hx ↦ ?_
    have he := hL x
    rw [hx] at he
    simpa using sub_eq_iff_eq_add.mp he
  let c (t : ℝ) := Real.cos (t * (Real.pi / 2))
  let s (t : ℝ) := Real.sin (t * (Real.pi / 2))
  let H (t : ℝ) (z : X × X) :=
    (c t • K (c t • z.1 + s t • z.2), c t • L (-s t • z.1 + c t • z.2))
  have h₀ : H 0 = Prod.map K L := by
    funext z
    simp [H, c, s, Prod.map]
  have h₁ : H 1 = fun _ ↦ (0 : X × X) := by
    funext z
    simp [H, c, Real.cos_pi_div_two]
  have hh : IsCompactAdmissibleHomotopyOn H (ball 0 r) := by
    refine ⟨isOpen_ball, ?_, ?_, ?_⟩
    · apply Continuous.continuousOn
      unfold H c s
      fun_prop
    · let F (z : ℝ × (X × X) × (X × X)) :=
        (c z.1 • (c z.1 • z.2.1.1 + s z.1 • z.2.1.2),
          c z.1 • (-s z.1 • z.2.2.1 + c z.1 • z.2.2.2))
      have hF : Continuous F := by
        unfold F c s
        fun_prop
      have hK := compact_ball hk r
      have hD := compact_ball hl r
      have hC := ((isCompact_Icc (a := (0 : ℝ)) (b := 1)).prod
        ((hK.prod hK).prod (hD.prod hD))).image hF
      refine hC.of_isClosed_subset isClosed_closure (closure_minimal ?_ hC.isClosed)
      rintro _ ⟨⟨t, x, y⟩, ⟨ht, hz⟩, rfl⟩
      change (x, y) ∈ ball ((0 : X), (0 : X)) r at hz
      rw [← ball_prod_same] at hz
      refine ⟨(t, (K x, K y), (L x, L y)), ⟨ht,
        ⟨subset_closure (mem_image_of_mem K hz.1), subset_closure (mem_image_of_mem K hz.2)⟩,
        ⟨subset_closure (mem_image_of_mem L hz.1), subset_closure (mem_image_of_mem L hz.2)⟩⟩, ?_⟩
      simp only [F, H, map_add, map_smul]
    · have hfix : {z ∈ ball (0 : X × X) r | ∃ t ∈ Icc (0 : ℝ) 1, H t z = z} = {0} := by
        ext ⟨x, y⟩
        constructor
        · rintro ⟨_, t, _, h⟩
          exact rotation_fixed hi hL (Real.cos_sq_add_sin_sq _)
            (congrArg Prod.fst h) (congrArg Prod.snd h)
        · intro hz
          rw [show (x, y) = (0 : X × X) from hz]
          exact ⟨mem_ball_self hr, 1, right_mem_Icc.mpr zero_le_one, by rw [h₁]⟩
      rw [hfix]
      exact isCompact_singleton
  have ha := hh.at_mem (left_mem_Icc.mpr zero_le_one)
  rw [h₀] at ha
  have he := leraySchauderIndex_homotopy hh
  rwa [h₀, h₁, leraySchauderIndex_const_of_mem isOpen_ball (mem_ball_self hr),
    index_prod hr hk hl hi hj ha] at he

/-- The Leray–Schauder index of a compact linear operator with no nonzero
fixed point is `1` or `-1` on every ball centered at the origin. -/
theorem linear_sign [CompleteSpace X] {K : X →L[ℝ] X} {r : ℝ}
    (hr : 0 < r) (hk : IsCompactOperator K)
    (hi : Function.Injective (ContinuousLinearMap.id ℝ X - K)) :
    Dynamics.leraySchauderIndex K (Metric.ball 0 r) = 1 ∨
    Dynamics.leraySchauderIndex K (Metric.ball 0 r) = -1 := by
  have hu : IsUnit (1 - K) := by
    rcases hk.hasEigenvalue_or_mem_resolventSet (one_ne_zero : (1 : ℝ) ≠ 0) with h | h
    · obtain ⟨x, hx⟩ := h.exists_hasEigenvector
      have he : K x = x := by simpa using hx.apply_eq_smul
      exact (hx.2 ((injective_sub_iff_forall_eq_zero K).mp hi x he)).elim
    · simpa [spectrum.mem_resolventSet_iff] using h
  obtain ⟨A, hA⟩ := hu.exists_right_inv
  let L := 1 - A
  have hl : IsCompactOperator L := by
    have h : L = -(K * A) := by
      rw [sub_mul, one_mul] at hA
      unfold L
      rw [← hA]
      abel
    rw [h]
    exact (hk.comp_clm A).neg
  have hL (v : X) : L v - K (L v) = -K v := by
    have h : (1 - K) * L = -K := by
      unfold L
      rw [mul_sub, mul_one, hA]
      abel
    exact DFunLike.congr_fun h v
  exact Int.isUnit_iff.mp (IsUnit.of_mul_eq_one _ (inverse_index_prod hr hk hl hi hL))

end CapillaryLp.LLN
