import CapillaryLp.LLNObliqueField

/-! # Third derivatives for the homogeneous Robin condition -/
noncomputable section
open Set Metric Filter Topology TauCeti
open scoped NNReal RealInnerProductSpace ContDiff Matrix.Norms.Elementwise

namespace CapillaryLp.DiskSpace.LLN.Oblique

variable {ι : Type} {n m : ℕ} {R l L : ℝ} {α : ℝ≥0} {x : E n}
    {A : ι → E n → DualMat n} {U : ι → E n → ℝ} {V : E n → E n}

theorem third_radial (hn : 0 < n) (hr : RangeCondition R α) (hl : 0 < l) (hL : l ≤ L)
    (hell : ∀ i x, x ∈ disk n R → EllipticBounds l L (A i x))
    (ha : ∀ i, ContDiff ℝ 2 (A i)) (hA : UniformRegular R α 1 A)
    (hu : ∀ i, C3 R (U i)) (hur : ∀ i, Regular R α 3 (U i))
    (hb : ∀ i, Robin R (U i)) (hU : UniformRegular R α 2 U)
    (hf : UniformRegular R α 1 (principalTrace A U)) :
    UniformRegular R α 0 (fun i x => D3 (U i) x x) := by
  let z (i : ι) := fieldD id U i - U i
  have hv : Smooth R (id : E n → E n) := fun _ _ => contDiffAt_id
  have hc := fun i => (hu i).c2
  have hw := field_two hu hv
  have hz (i : ι) : C2 R (z i) := fun x hx => (hw i x hx).sub (hc i x hx)
  have he (i : ι) : Regular R α 2 (z i) :=
    (((hur i).grad hr.pos (hc i)).ap (regular_smooth hr.high.le hv 2) hr.low).sub (hur i).down
  have hZ : UniformRegular R α 1 z := (uniform_field hr hc hU hv).sub hU.down
  have hF := uniform_subtrace hw hc (field_trace hr ha hA hu hU hf hv) hf.down
  have h₂ : UniformRegular R α 0 (fun i => D2 (z i)) :=
    dirichlet hn hr hl hL hell hA.uniform hz he (uniform_D hr hz hZ).uniform hF.uniform
      (fun i x hx => sub_eq_zero.mpr (hb i x hx))
  refine ((h₂.add (uniform_D2 hr hc hU)).sub (uniform_comm hr hu hU hv)).congr ?_
  intro i x hx
  change D2 (fieldD id U i - U i) x + D2 (U i) x - comm id U i x = _
  rw [Interior.D2_sub (hw i x hx) (hc i x hx),sub_add_cancel,comm,sub_sub_cancel]
  rfl

theorem third_tangent (hn : 0 < n) (hr : RangeCondition R α) (hl : 0 < l)
    (hell : ∀ i x, x ∈ disk n R → EllipticBounds l L (A i x))
    (ha : ∀ i, ContDiff ℝ 2 (A i)) (hA : UniformRegular R α 1 A)
    (hu : ∀ i, C3 R (U i)) (hb : ∀ i, Robin R (U i)) (hU : UniformRegular R α 2 U)
    (hf : UniformRegular R α 1 (principalTrace A U))
    (hrd : UniformRegular R α 0 (fun i x => D3 (U i) x x)) (hv : Tangent R V) :
    UniformRegular R α 0 (fun i x => D3 (U i) x (V x)) := by
  have hc := fun i => (hu i).c2
  have hw := field_two hu hv.reg
  have hW := uniform_field hr hc hU hv.reg
  have hh := uniform_comm hr hu hU hv.reg
  have hv' := UniformRegular.of_smooth (ι:=ι) hr hv.reg 0
  have hi := UniformRegular.of_smooth (n:=n) (ι:=ι) (f:=id) hr (fun _ _ => contDiffAt_id) 0
  have he : UniformRegular R α 0 (fun i x => D2 (fieldD V U i) x x) := by
    refine ((hrd.ap hv').add (hh.ap hi)).congr ?_
    intro i x hx
    change D3 (U i) x x (V x) + (D2 (fieldD V U i) x x - D3 (U i) x (V x) x) = _
    rw [D3_left (hu i x hx) x (V x),add_sub_cancel]
  have hF := field_trace hr ha hA hu hU hf hv.reg
  have hH := symmetric_trace hr hA.uniform hw hF.uniform he.uniform
  have h₂ : UniformRegular R α 0 (fun i => D2 (fieldD V U i)) :=
    (symmetric_common hr hl hA.uniform hell).schauder hn hr.pos hr.low hr.high hw
      (fun i => hv.robin hr.pos (hc i) (hb i)) hW.uniform (uniform_D hr hw hW).uniform hH
  refine (h₂.sub hh).congr ?_
  intro i x _
  change D2 (fieldD V U i) x - comm V U i x = _
  rw [comm,sub_sub_cancel]
  rfl

theorem third (hn : 0 < n) (hr : RangeCondition R α) (hl : 0 < l) (hL : l ≤ L)
    (hell : ∀ i x, x ∈ disk n R → EllipticBounds l L (A i x))
    (ha : ∀ i, ContDiff ℝ 2 (A i)) (hA : UniformRegular R α 1 A)
    (hu : ∀ i, C3 R (U i)) (hur : ∀ i, Regular R α 3 (U i))
    (hb : ∀ i, Robin R (U i)) (hU : UniformRegular R α 2 U)
    (hf : UniformRegular R α 1 (principalTrace A U)) : UniformRegular R α 3 U := by
  have hc := fun i => (hu i).c2
  have hg := uniform_D hr hc hU
  have hh := uniform_D2 hr hc hU
  have hrd := third_radial hn hr hl hL hell ha hA hu hur hb hU hf
  have ht (a : E n) := third_tangent hn hr hl hell ha hA hu hb hU hf hrd (dir_tangent R a)
  have h₃ : UniformRegular R α 0 (fun i => D3 (U i)) := by
    apply UniformRegular.clm hr
    intro a
    have hs := UniformRegular.of_smooth (ι:=ι) (f:=fun x : E n => (stretch R x)⁻¹) hr
      (fun x _ => (stretch_cd R n).contDiffAt.inv (stretch_pos hr.pos x).ne') 0
    have hq := UniformRegular.of_smooth (ι:=ι) (f:=fun x => trim R x * ⟪x,a⟫) hr
      (fun _ _ => (trim_cd R n).contDiffAt.mul (contDiffAt_id.inner ℝ contDiffAt_const)) 0
    refine (hs.smul ((ht a).add (hq.smul hrd))).congr ?_
    intro i x _
    simp only
    rw [dir,map_sub,map_smul,map_smul,sub_add_cancel,inv_smul_smul₀ (stretch_pos hr.pos x).ne']
  refine ⟨hU.uniform,_,⟨hg.uniform,_,⟨hh.uniform,_,h₃,?_⟩,?_⟩,?_⟩
  · exact fun i x hx => ((cd3_D2 (hu i x hx)).differentiableAt one_ne_zero).hasFDerivAt.hasFDerivWithinAt
  · exact fun i x hx => ((hc i).diffD hx).hasFDerivAt.hasFDerivWithinAt
  · exact fun i x hx => ((hc i).diff hx).hasFDerivAt.hasFDerivWithinAt

end CapillaryLp.DiskSpace.LLN.Oblique
