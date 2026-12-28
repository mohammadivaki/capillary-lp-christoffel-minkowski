import CapillaryLp.LLNFormulaLinear
import CapillaryLp.LLNPrincipal
import CapillaryLp.UniformAlgebra

/-! # Cancellation of the highest derivatives in the first two equations

We separate the Hessian variable from all the lower derivatives. For the
Laplacian only the diagonal second derivatives of a composite are needed.
-/
noncomputable section

open Set Metric Filter Topology TauCeti
open scoped NNReal RealInnerProductSpace ContDiff Matrix.Norms.Elementwise

namespace CapillaryLp.DiskSpace.LLN

variable {ι X Y Z : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {n : ℕ} {R : ℝ} {α : ℝ≥0} {x : E n}

namespace Interior

variable {f : E n → X} {g : E n → Y} {P : X × Y → ℝ}

def pair (f : E n → X) (g : E n → Y) (x : E n) := (f x,g x)

def vertical (P : X × Y → ℝ) (z : X × Y) : Y →L[ℝ] ℝ :=
  (fderiv ℝ P z).comp (ContinuousLinearMap.inr ℝ X Y)

theorem diagonal_chain {G : X → ℝ} {F : E n → X} (hG : ContDiff ℝ ∞ G)
    (hF : ContDiffAt ℝ 2 F x) (a : E n) :
    D2 (G ∘ F) x a a =
      DD G (F x) (fderiv ℝ F x a) (fderiv ℝ F x a) + fderiv ℝ G (F x) (D2V F x a a) := by
  have hc : ContDiff ℝ 2 G := hG.of_le (by simp)
  have he := (Jet.along (hc.contDiffAt.comp x hF) a).unique
    ((Jet.along hF a).comp hc.contDiffAt)
  simpa only [zero_smul,add_zero] using he

theorem pair_D2 (hf : ContDiffAt ℝ 2 f x) (hg : ContDiffAt ℝ 2 g x) (a : E n) :
    D2V (pair f g) x a a = (D2V f x a a, D2V g x a a) := by
  have hp : ContDiffAt ℝ 2 (pair f g) x := hf.prodMk hg
  have hl := CapillaryLp.D2_linear (ContinuousLinearMap.fst ℝ X Y) hp a a
  have hr := CapillaryLp.D2_linear (ContinuousLinearMap.snd ℝ X Y) hp a a
  exact Prod.ext hl.symm hr.symm

theorem trace_chain (hP : ContDiff ℝ ∞ P) (hf : ContDiffAt ℝ 2 f x)
    (hg : ContDiffAt ℝ 2 g x) :
    S₁ (P ∘ pair f g) x - (∑ j, vertical P (pair f g x) (D2V g x (e j) (e j))) =
      ∑ j, (DD P (pair f g x) (fderiv ℝ (pair f g) x (e j)) (fderiv ℝ (pair f g) x (e j)) +
        fderiv ℝ P (pair f g x) (D2V f x (e j) (e j),0)) := by
  have hp : ContDiffAt ℝ 2 (pair f g) x := hf.prodMk hg
  rw [S₁,lap,← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [diagonal_chain hP hp,pair_D2 hf hg,
    show (D2V f x (e j) (e j),D2V g x (e j) (e j)) =
      (D2V f x (e j) (e j),(0:Y)) + (0,D2V g x (e j) (e j)) by simp, map_add]
  change _ + (_ + _) - fderiv ℝ P (pair f g x) (0,D2V g x (e j) (e j)) = _
  abel

theorem normal_chain (hP : ContDiff ℝ ∞ P) (hf : DifferentiableAt ℝ f x)
    (hg : DifferentiableAt ℝ g x) (R : ℝ) :
    S₂ R (P ∘ pair f g) x - vertical P (pair f g x) (fderiv ℝ g x (outward R x)) =
      fderiv ℝ P (pair f g x) (fderiv ℝ f x (outward R x),0) + P (pair f g x) := by
  have hp : DifferentiableAt ℝ (pair f g) x := hf.prodMk hg
  have hd : fderiv ℝ (pair f g) x (outward R x) =
      (fderiv ℝ f x (outward R x),0) + (0,fderiv ℝ g x (outward R x)) := by
    rw [show fderiv ℝ (pair f g) x = _ from (hf.hasFDerivAt.prodMk hg.hasFDerivAt).fderiv]
    simp
  rw [S₂,fderiv_comp _ (hP.differentiable (by simp) _) hp,ContinuousLinearMap.comp_apply,hd,map_add]
  change _ + _ + P (pair f g x) - fderiv ℝ P (pair f g x) (0,fderiv ℝ g x (outward R x)) = _
  abel

variable [FiniteDimensional ℝ X] [FiniteDimensional ℝ Y]
    {F : ι → E n → X} {G : ι → E n → Y}

theorem trace_regular (hR : 0 < R) (hP : ContDiff ℝ ∞ P)
    (hf : UniformRegular R α 3 F) (hg : UniformRegular R α 2 G)
    (cf : ∀ i, ∀ x ∈ disk n R, ContDiffAt ℝ 2 (F i) x)
    (cg : ∀ i, ∀ x ∈ disk n R, ContDiffAt ℝ 2 (G i) x) :
    UniformRegular R 1 0 (fun i x => S₁ (P ∘ pair (F i) (G i)) x -
      ∑ j, vertical P (pair (F i) (G i) x) (D2V (G i) x (e j) (e j))) := by
  let W i := pair (F i) (G i)
  have hw : UniformRegular R α 2 W := hf.down.prod hg
  have hD := hw.diff hR (fun i x hx => cd2_diff ((cf i x hx).prodMk (cg i x hx)))
  have hDf := hf.diff hR (fun i x hx => cd2_diff (cf i x hx))
  have hDD := hDf.diff hR (fun i x hx => cd2_diffD (cf i x hx))
  have hP' := hP.fderiv_right (m:=∞) (by simp)
  have hP'' := hP'.fderiv_right (m:=∞) (by simp)
  have hsum (j : Fin n) : Uniform 1 (fun i x =>
      DD P (W i x) (fderiv ℝ (W i) x (e j)) (fderiv ℝ (W i) x (e j)) +
        fderiv ℝ P (W i x) (D2V (F i) x (e j) (e j),0)) (disk n R) := by
    have hu := hD.lip_base.eval (e j)
    have hv := (hDD.lip_base.eval (e j)).eval (e j)
    have ha := ((hw.lip_base.map hP'').ap hu).ap hu
    have hb := (hw.lip_base.map hP').ap (hv.linear (ContinuousLinearMap.inl ℝ X Y))
    exact ha.add hb
  exact (Uniform.sum Finset.univ hsum).congr fun i x hx =>
    (trace_chain hP (cf i x hx) (cg i x hx)).symm

set_option maxHeartbeats 600000 in
theorem normal_regular (hR : 0 < R) (hP : ContDiff ℝ ∞ P)
    (hf : UniformRegular R α 3 F) (hg : UniformRegular R α 2 G)
    (cf : ∀ i, ∀ x ∈ disk n R, ContDiffAt ℝ 2 (F i) x)
    (cg : ∀ i, ∀ x ∈ disk n R, ContDiffAt ℝ 2 (G i) x) :
    UniformRegular R 1 1 (fun i x => S₂ R (P ∘ pair (F i) (G i)) x -
      vertical P (pair (F i) (G i) x) (fderiv ℝ (G i) x (outward R x))) := by
  let W i := pair (F i) (G i)
  have hw : UniformRegular R 1 1 W := (hf.down.prod hg).lip
  have hD := (hf.diff hR (fun i x hx => cd2_diff (cf i x hx))).lip
  have hn : UniformRegular R 1 1 (fun _ : ι => (outward R : E n → E n)) :=
    UniformRegular.smooth (f:=outward R) (fun _ _ => (contDiffAt_const (c:=R⁻¹)).smul contDiffAt_id) 1
  have he := (hD.prod hn).post (P:=fun z => z.1 z.2) (contDiff_fst.clm_apply contDiff_snd)
  have ht := he.linear (ContinuousLinearMap.inl ℝ X Y)
  have hp := hw.post (hP.fderiv_right (m:=∞) (by simp))
  have ha := (hp.prod ht).post (P:=fun z => z.1 z.2) (contDiff_fst.clm_apply contDiff_snd)
  have hh := (ha.prod (hw.post hP)).post (P:=fun z => z.1 + z.2) (contDiff_fst.add contDiff_snd)
  refine hh.congr ?_
  intro i x hx
  have heq := normal_chain hP (cd2_diff (cf i x hx)) (cd2_diff (cg i x hx)) R
  exact heq.symm

end Interior
end CapillaryLp.DiskSpace.LLN
