import CapillaryLp.LLNInterior
import CapillaryLp.LLNFormulaUniform
import CapillaryLp.LLNFormulaBounds

/-! # The commutator of the auxiliary operators with a linear equation -/
noncomputable section

open Set Metric Filter Topology TauCeti
open scoped NNReal RealInnerProductSpace ContDiff Matrix.Norms.Elementwise

namespace CapillaryLp.DiskSpace.LLN

variable {ι X Y Z : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {n : ℕ} {R : ℝ} {α : ℝ≥0} {x : E n}

namespace Interior

variable {f : E n → X} {g : E n → Y} {P : X × Y → ℝ}

variable [FiniteDimensional ℝ X] [FiniteDimensional ℝ Y]
    {F : ι → E n → X} {G : ι → E n → Y}

theorem trace_holder (hR : 0 < R) (hP : ContDiff ℝ ∞ P)
    (hf : UniformRegular R α 2 F) (hg : UniformRegular R α 1 G)
    (cf : ∀ i, ∀ x ∈ disk n R, ContDiffAt ℝ 2 (F i) x)
    (cg : ∀ i, ∀ x ∈ disk n R, ContDiffAt ℝ 2 (G i) x) :
    UniformRegular R α 0 (fun i x => S₁ (P ∘ pair (F i) (G i)) x -
      ∑ j, vertical P (pair (F i) (G i) x) (D2V (G i) x (e j) (e j))) := by
  let W i := pair (F i) (G i)
  have hw : UniformRegular R α 1 W := hf.down.prod hg
  have hD := hw.diff hR (fun i x hx => cd2_diff ((cf i x hx).prodMk (cg i x hx)))
  have hDf := hf.diff hR (fun i x hx => cd2_diff (cf i x hx))
  have hDD := hDf.diff hR (fun i x hx => cd2_diffD (cf i x hx))
  have hP' := hP.fderiv_right (m:=∞) (by simp)
  have hP'' := hP'.fderiv_right (m:=∞) (by simp)
  have hsum (j : Fin n) : Uniform α (fun i x =>
      DD P (W i x) (fderiv ℝ (W i) x (e j)) (fderiv ℝ (W i) x (e j)) +
        fderiv ℝ P (W i x) (D2V (F i) x (e j) (e j),0)) (disk n R) := by
    have hu := hD.uniform.eval (e j)
    have hv := (hDD.uniform.eval (e j)).eval (e j)
    have ha := ((hw.uniform.map hP'').ap hu).ap hu
    have hb := (hw.uniform.map hP').ap (hv.linear (ContinuousLinearMap.inl ℝ X Y))
    exact ha.add hb
  exact (Uniform.sum Finset.univ hsum).congr fun i x hx =>
    (trace_chain hP (cf i x hx) (cg i x hx)).symm

set_option maxHeartbeats 600000 in
theorem normal_holder (hr : RangeCondition R α) (hP : ContDiff ℝ ∞ P)
    (hf : UniformRegular R α 2 F) (hg : UniformRegular R α 1 G)
    (cf : ∀ i, ∀ x ∈ disk n R, ContDiffAt ℝ 2 (F i) x)
    (cg : ∀ i, ∀ x ∈ disk n R, ContDiffAt ℝ 2 (G i) x) :
    UniformRegular R α 1 (fun i x => S₂ R (P ∘ pair (F i) (G i)) x -
      vertical P (pair (F i) (G i) x) (fderiv ℝ (G i) x (outward R x))) := by
  let W i := pair (F i) (G i)
  have hw : UniformRegular R α 1 W := hf.down.prod hg
  have hD := (hf.diff hr.pos (fun i x hx => cd2_diff (cf i x hx)))
  have hn : UniformRegular R α 1 (fun _ : ι => (outward R : E n → E n)) :=
    uniform_outward hr 1
  have he := (hD.prod hn).post (P:=fun z => z.1 z.2) (contDiff_fst.clm_apply contDiff_snd)
  have ht := he.linear (ContinuousLinearMap.inl ℝ X Y)
  have hp := hw.post (hP.fderiv_right (m:=∞) (by simp))
  have ha := (hp.prod ht).post (P:=fun z => z.1 z.2) (contDiff_fst.clm_apply contDiff_snd)
  have hh := (ha.prod (hw.post hP)).post (P:=fun z => z.1 + z.2) (contDiff_fst.add contDiff_snd)
  refine hh.congr ?_
  intro i x hx
  have heq := normal_chain hP (cd2_diff (cf i x hx)) (cd2_diff (cg i x hx)) R
  exact heq.symm

theorem shifted_trace_holder {X Y : Type}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]
    {F : ι → E n → X} {G : ι → E n → Y} {P : X × Y → ℝ}
    (hR : 0 < R) (hP : ContDiff ℝ ∞ P)
    (hf : UniformRegular R α 2 F) (hg : UniformRegular R α 1 G)
    (cf : ∀ i, ∀ x ∈ disk n R, ContDiffAt ℝ 2 (F i) x)
    (cg : ∀ i, ∀ x ∈ disk n R, ContDiffAt ℝ 2 (G i) x) (d : ℝ) :
    UniformRegular R α 0 (fun i x => S₁ (P ∘ pair (F i) (G i)) x -
      ((∑ j, vertical P (pair (F i) (G i) x) (D2V (G i) x (e j) (e j))) -
        d * vertical P (pair (F i) (G i) x) (G i x))) := by
  have ht := trace_holder hR hP hf hg cf cg
  have hv : ContDiff ℝ ∞ (vertical P) :=
    (hP.fderiv_right (m:=∞) (by simp)).clm_comp contDiff_const
  have ha := ((hf.down.prod hg).uniform.map hv).ap hg.uniform
  have hb := ha.map (P:=fun t => d * t) (contDiff_const.mul contDiff_id)
  exact (ht.uniform.add hb).congr fun i x _ => by rw [sub_sub_eq_add_sub]; unfold pair; ring

end Interior

variable {U : ι → E n → ℝ}

theorem boundary_holder (hr : RangeCondition R α) (hu : ∀ i, C2 R (U i))
    (H : UniformRegular R α 3 U) (d c N : ℝ) :
    UniformRegular R α 1 (fun i => boundaryRemainder R d c N (U i)) := by
  have H₀ : UniformRegular R α 3 U := H
  have H₁ : UniformRegular R α 2 (fun i => fderiv ℝ (U i)) :=
    H₀.diff hr.pos (fun i _ hx => (hu i).diff hx)
  have H₂ : UniformRegular R α 1 (fun i => D2 (U i)) :=
    H₁.diff hr.pos (fun i _ hx => (hu i).diffD hx)
  have Hν : UniformRegular R α 1 (fun _ : ι => outward (n:=n) R) :=
    uniform_outward hr 1
  have H₃ : UniformRegular R α 1 (fun i => lap (U i)) := H₂.linear (traceForm n)
  have Hd := (H₁.down.prod Hν).post
    (P:=fun z : Form n × E n => z.1 z.2) (by fun_prop)
  have Hn := (H₂.prod Hν).post
    (P:=fun z : Bil n × E n => z.1 z.2 z.2) (by fun_prop)
  exact (H₃.prod (Hn.prod (Hd.prod H₀.down.down))).post
    (P:=fun z : ℝ × ℝ × ℝ × ℝ =>
      (2*d-c) * (z.1 - z.2.1 - ((n:ℝ)-1)/R * z.2.2.1) +
        d * (((n:ℝ)-1)/R + (N-1)*R) * z.2.2.1 + (N+c) * z.2.2.2) (by fun_prop)

end CapillaryLp.DiskSpace.LLN
