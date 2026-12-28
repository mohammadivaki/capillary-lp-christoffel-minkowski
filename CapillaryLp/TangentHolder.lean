import CapillaryLp.MotionSource

/-! # Two derivatives of the first tangential derivative -/
noncomputable section

open Set Metric Filter Topology TauCeti
open scoped NNReal RealInnerProductSpace ContDiff

namespace CapillaryLp.DiskSpace

variable {ι : Type} {n : ℕ} {R : ℝ} {α : ℝ≥0} {x y : E n}
    {X Y Z : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {f f' : E n → X} {g : E n → Y} {D : E n → E n →L[ℝ] X} {m j : ℕ}
    {u v : E n → ℝ} {a b : E n}

variable {F H : ι → E n → X} {G : ι → E n → Y}
    {r t : ℝ} {T : ι → ℝ} {Φ : ℝ → E n → E n}

variable {V : E n → E n}

variable {U : ι → E n → ℝ} {A : E n → DualMat n}
open Matrix
open scoped Matrix.Norms.Elementwise


theorem secant_sequence (hr : 0 < r) :
    ∃ T : ℕ → ℝ, (∀ i, T i ∈ Ioc 0 r) ∧ Tendsto T atTop (𝓝[>] 0) := by
  obtain ⟨u,_,hpos,hu⟩ := exists_seq_strictAnti_tendsto_nhdsWithin (0:ℝ)
  obtain ⟨j,hj⟩ := eventually_atTop.1
    ((hu.mono_right nhdsWithin_le_nhds).eventually (gt_mem_nhds hr))
  exact ⟨fun i => u (i+j),fun i => ⟨hpos _,(hj _ (Nat.le_add_left _ _)).le⟩,
    hu.comp (tendsto_add_atTop_nat j)⟩

theorem Moves.limit (h : Moves R r Φ V) {T : ℕ → ℝ} (hl : Tendsto T atTop (𝓝[>] 0))
    (hu : C2 R u) (hx : x ∈ disk n R) :
    Tendsto (fun i => sec Φ u (T i) x) atTop (𝓝 (fderiv ℝ u x (V x))) := by
  have hd : DifferentiableAt ℝ u (Φ 0 x) := by rw [h.zero]; exact hu.diff hx
  have he := hd.hasFDerivAt.comp_hasDerivAt 0 (h.speed x hx)
  have ht := (he.tendsto_slope.mono_left (nhdsGT_le_nhdsNE 0)).comp hl
  simpa only [slope_def_field,Function.comp_def,h.zero,id_eq,sub_zero,sec,Pi.smul_apply,Pi.sub_apply,
    smul_eq_mul,div_eq_inv_mul] using ht

theorem Moves.regular (h : Moves R r Φ V) (hr : RangeCondition R α)
    (hn : 0 < n) (ha : PrincipalPart R α A) (hs : Smooth R A)
    (hu : C2 R u) (hb : Robin R u) (hf : Regular R α 2 u)
    (hg : Regular R α 1 (linearOp A u)) :
    Regular R α 2 (fun x => fderiv ℝ u x (V x)) := by
  obtain ⟨T,ht,hl⟩ := secant_sequence h.pos
  have hc (i) := h.sec_c2 hu (Ioc_subset_Icc_self (ht i))
  have he (i) := h.sec_robin hu hb (Ioc_subset_Icc_self (ht i))
  have hv := h.sec_uniform hr ht hu hf
  have hd := h.sec_gradient hr ht hu hf
  have hh := (ha.common hr.low).schauder hn hr.pos hr.low hr.high hc he hv hd
    (h.source hr ht hu hf hs hg)
  exact uniform_closed_two hr.low hc hv hd hh (fun _ hx => h.limit hl hu hx)

theorem direction_reg (hr : RangeCondition R α)
    (hn : 0 < n) (ha : PrincipalPart R α A) (hs : Smooth R A)
    (hu : C2 R u) (hb : Robin R u) (hf : Regular R α 2 u)
    (hg : Regular R α 1 (linearOp A u)) (a : E n) :
    Regular R α 2 (fun x => fderiv ℝ u x (dir R a x)) := by
  obtain ⟨_,h⟩ := dir_moves hr.pos a
  exact h.regular hr hn ha hs hu hb hf hg


end CapillaryLp.DiskSpace

