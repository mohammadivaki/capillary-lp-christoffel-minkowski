import CapillaryLp.LLNFormulaLinear
import CapillaryLp.LLNFormulaBoundary
import CapillaryLp.FrozenOperator

/-! # Hölder bounds for the operators of Li, Liu and Nguyen -/

noncomputable section

open Set Metric Filter Topology
open scoped NNReal RealInnerProductSpace ContDiff Matrix.Norms.Elementwise

namespace CapillaryLp.DiskSpace.LLN

variable {n : ℕ} {R N : ℝ} {u v y h : E n → ℝ} {x a : E n}
    {A : E n → DualMat n} {β : E n → E n}

variable {ι : Type} {α : ℝ≥0} {U Y H : ι → E n → ℝ} {B : ι → E n → DualMat n}
    {m : ℕ}

theorem uniform_radial (hr : RangeCondition R α) (m : ℕ) (d : ℝ) :
    UniformRegular R α m (fun _ : ι => fun z : E n => d • z) :=
  UniformRegular.fixed (regular_smooth hr.high.le
    (fun _ _ => contDiffAt_id.const_smul _) m) hr.low

theorem uniform_outward (hr : RangeCondition R α) (m : ℕ) :
    UniformRegular R α m (fun _ : ι => outward (n:=n) R) :=
  uniform_radial hr m R⁻¹

theorem uniform_D (hr : RangeCondition R α) (hu : ∀ i, C2 R (U i))
    (hU : UniformRegular R α (m+1) U) :
    UniformRegular R α m (fun i => fderiv ℝ (U i)) :=
  hU.diff hr.pos (fun i _ hx => (hu i).diff hx)

theorem uniform_D2 (hr : RangeCondition R α) (hu : ∀ i, C2 R (U i))
    (hU : UniformRegular R α (m+2) U) :
    UniformRegular R α m (fun i => D2 (U i)) :=
  (uniform_D hr hu hU).diff hr.pos (fun i _ hx => (hu i).diffD hx)

theorem uniform_D3 (hr : RangeCondition R α) (hu : ∀ i, C3 R (U i))
    (hU : UniformRegular R α (m+3) U) :
    UniformRegular R α m (fun i => D3 (U i)) :=
  (uniform_D2 hr (fun i => (hu i).c2) hU).diff hr.pos
    (fun i _ hx => (cd3_D2 (hu i _ hx)).differentiableAt one_ne_zero)

theorem uniform_lap (hr : RangeCondition R α) (hu : ∀ i, C2 R (U i))
    (hU : UniformRegular R α (m+2) U) :
    UniformRegular R α m (fun i => lap (U i)) :=
  (uniform_D2 hr hu hU).linear (traceForm n)

theorem uniform_S₁ (hr : RangeCondition R α) (hy : ∀ i, C2 R (Y i))
    (hY : UniformRegular R α 2 Y) : UniformRegular R α 0 (fun i => S₁ (Y i)) :=
  uniform_lap hr hy hY

theorem uniform_S₂ (hr : RangeCondition R α) (hy : ∀ i, C2 R (Y i))
    (hY : UniformRegular R α 2 Y) : UniformRegular R α 1 (fun i => S₂ R (Y i)) :=
  ((uniform_D hr hy hY).prod ((uniform_outward hr 1).prod hY.down)).post
    (P:=fun z : Form n × E n × ℝ => z.1 z.2.1 + z.2.2) (by fun_prop)

theorem uniform_T (hr : RangeCondition R α) (hh : ∀ i, C3 R (H i))
    (hH : UniformRegular R α 3 H) : UniformRegular R α 1 (fun i => T R (H i)) := by
  have hc := fun i => (hh i).c2
  have Hν := uniform_outward (n:=n) (ι:=ι) hr 1
  have Hd := ((uniform_D hr hc hH).down.prod Hν).post
    (P:=fun z : Form n × E n => z.1 z.2) (by fun_prop)
  have Hn := ((uniform_D2 hr hc hH).prod Hν).post
    (P:=fun z : Bil n × E n => z.1 z.2 z.2) (by fun_prop)
  exact ((uniform_lap hr hc hH).prod (Hn.prod (Hd.prod hH.down.down))).post
    (P:=fun z : ℝ × ℝ × ℝ × ℝ =>
      z.1 - z.2.1 - ((n:ℝ)-1)/R * z.2.2.1 - z.2.2.2) (by fun_prop)

theorem uniform_P₁ (hr : RangeCondition R α) (hu : ∀ i, C4 R (U i))
    (hU : UniformRegular R α 4 U) (hB : UniformRegular R α 1 B) (N : ℝ) :
    UniformRegular R α 0 (fun i => P₁ (B i) N (U i)) := by
  have hc := fun i => (hu i).c3.c2
  have HL := uniform_lap hr hc hU
  have Hd := (uniform_D2 hr (fun i => lap_c2 (hu i)) HL).linear (matOf n)
  have Hh := (uniform_D2 hr hc hU).down.down.linear (matOf n)
  have Hp := @UniformRegular.prod ι n R α (DualMat n) _ _ _ _ _ 0 B _
    (inferInstanceAs (FiniteDimensional ℝ (DualMat n))) _ hB.down (Hd.prod Hh)
  exact @UniformRegular.post ι n R α _ ℝ _ _ _ _ 0 _
    (inferInstanceAs (FiniteDimensional ℝ (DualMat n × Mat n × Mat n))) _ Hp
    (fun z => z.1 z.2.1 - N * z.1 z.2.2) (by fun_prop)

theorem uniform_P₂ (hr : RangeCondition R α) (hu : ∀ i, C4 R (U i))
    (hU : UniformRegular R α 4 U) (hB : UniformRegular R α 1 B) :
    UniformRegular R α 1 (fun i => P₂ R (B i) (U i)) := by
  have Hd := uniform_D3 hr (fun i => (hu i).c3) hU
  have Hn := (Hd.prod (uniform_outward hr 1)).post
    (P:=fun z : Tri n × E n => z.1 z.2) (by fun_prop)
  have Hp := @UniformRegular.prod ι n R α (DualMat n) _ _ _ _ _ 1 B _
    (inferInstanceAs (FiniteDimensional ℝ (DualMat n))) _ hB (Hn.linear (matOf n))
  exact @UniformRegular.post ι n R α _ ℝ _ _ _ _ 1 _
    (inferInstanceAs (FiniteDimensional ℝ (DualMat n × Mat n))) _ Hp
    (fun z => z.1 z.2) (by fun_prop)

theorem uniform_P₃ (hr : RangeCondition R α) (hu : ∀ i, C4 R (U i))
    (hU : UniformRegular R α 4 U) (d N : ℝ) :
    UniformRegular R α 1 (fun i => P₃ R (fun x => d • x) N (U i)) := by
  have hc := fun i => (hu i).c3.c2
  have Hν := uniform_outward (n:=n) (ι:=ι) hr 1
  have Hb := uniform_radial (n:=n) (ι:=ι) hr 1 d
  have H₁ := ((uniform_D hr hc hU).down.down.prod Hb).post
    (P:=fun z : Form n × E n => z.1 z.2) (by fun_prop)
  have H₂ := ((uniform_D2 hr hc hU).down.prod (Hν.prod Hb)).post
    (P:=fun z : Bil n × E n × E n => z.1 z.2.1 z.2.2) (by fun_prop)
  have H₃ := ((uniform_D3 hr (fun i => (hu i).c3) hU).prod Hb).post
    (P:=fun z : Tri n × E n => z.1 z.2) (by fun_prop)
  have Hn := (H₃.prod Hν).post (P:=fun z : Bil n × E n => z.1 z.2 z.2) (by fun_prop)
  have Ht := H₃.linear (traceForm n)
  have Hp := (Ht.prod (Hn.prod (H₂.prod (H₁.prod hU.down.down.down)))).post
    (P:=fun z : ℝ × ℝ × ℝ × ℝ × ℝ =>
      z.1 - z.2.1 - ((n:ℝ)-1)/R * z.2.2.1 - N * z.2.2.2.1 - N * z.2.2.2.2) (by fun_prop)
  refine Hp.congr ?_
  intro i x hx
  have hi := (hu i).c3 _ hx
  rw [P₃,tangentialLap_weighted R hi,tangentialLap_directional R hi]
  rfl

end CapillaryLp.DiskSpace.LLN
