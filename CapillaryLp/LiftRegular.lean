import CapillaryLp.LiftDerivative

/-! # Gain of one derivative for the extension of Robin data -/
noncomputable section

open Set Metric Filter Topology TauCeti
open scoped NNReal RealInnerProductSpace ContDiff

namespace CapillaryLp.DiskSpace

variable {ι : Type} {n : ℕ} {R : ℝ} {α : ℝ≥0} {x y : E n}
    {X Y Z : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {f f' : E n → X} {g : E n → Y} {D : E n → E n →L[ℝ] X} {m j : ℕ}
    {u v : E n → ℝ} {a b : E n}

open MeasureTheory

variable {s : Set (E n)} {F : E n × E n → X} {G : E n × E n → E n}

variable {η : E n → ℝ} {K : E n × E n → ℝ}


def componentD (R : ℝ) (η : E n → ℝ) (b : E n) (j : Fin n) (p : E n × E n) :=
  fderiv ℝ (component η (fun y => shiftDir R b (p.1,y)) j) p.2 (e j)

theorem Cutoff.componentD_cd (h : Cutoff R η) (b : E n) (j : Fin n) :
    ContDiff ℝ ∞ (componentD R η b j) := by
  let G (p : E n × E n) (y : E n) := component η (fun z => shiftDir R b (p.1,z)) j y
  have hc : ContDiff ℝ ∞ (Function.uncurry G) :=
    (h.smooth.comp contDiff_snd).mul (contDiff_const.inner ℝ
      ((shiftDir_cd R b).comp (contDiff_fst.fst.prodMk contDiff_snd)))
  exact (hc.fderiv (g:=Prod.snd) contDiff_snd (m:=∞) (by simp)).clm_apply contDiff_const

theorem Cutoff.mean_parts (h : Cutoff R η) (hu : ContDiff ℝ 1 u) (x b : E n) :
    depth R x * fderiv ℝ (meanValue R η u) x b =
      - ∑ j : Fin n, averageOp R (componentD R η b j) u x := by
  let g (y : E n) := x + depth R x • y
  have hg : ContDiff ℝ 1 g := contDiff_const.add (contDiff_id.const_smul (depth R x))
  have hc := (shiftDir_cd R b).comp ((contDiff_const (c:=x)).prodMk (contDiff_id (E:=E n)))
  have he := field_parts (disk_compact n R) (h.smooth.of_le (by simp)) h.support
    (hu.comp hg) (hc.of_le (by simp))
  rw [h.mean_deriv hu,← integral_const_mul]
  refine Eq.trans ?_ he
  apply setIntegral_congr_fun measurableSet_closedBall
  intro y _
  let a := shiftDir R b (x,y)
  have hd : HasFDerivAt g (depth R x • ContinuousLinearMap.id ℝ _) y :=
    ((hasFDerivAt_id y).const_smul (depth R x)).const_add x
  dsimp only
  rw [((hu.differentiable one_ne_zero (g y)).hasFDerivAt.comp y hd).fderiv]
  change depth R x * (η y * fderiv ℝ u (g y) a) = η y * fderiv ℝ u (g y) (depth R x • a)
  rw [map_smul,smul_eq_mul,mul_left_comm]

theorem Cutoff.regular (h : Cutoff R η) (hr : RangeCondition R α)
    (hu : Regular R α (m+1) u) (hc : ContDiff ℝ (↑(m+1:ℕ)) u) :
    Regular R α (m+2) (normalLift R η u) := by
  have h₁ : ContDiff ℝ 1 u := hc.of_le (by norm_cast; omega)
  have hd := regular_smooth (R:=R) hr.high.le (f:=depth (n:=n) R)
    (fun _ _ => (depth_cd _ _).contDiffAt) (m+1)
  have hm : Regular R α (m+1) (meanValue R η u) :=
    average_regular hr (h.smooth.comp contDiff_snd) hu hc
  refine ⟨(hd.mul hm hr.low).holds,fderiv ℝ (normalLift R η u),?_,?_⟩
  · apply Regular.clm hr.high.le
    intro b
    have hg := regular_smooth (R:=R) hr.high.le (f:=fderiv ℝ (depth (n:=n) R))
      (fun _ _ => ((depth_cd _ _).fderiv_right (m:=∞) (by simp)).contDiffAt) (m+1)
    have ht (j : Fin n) := average_regular hr (h.componentD_cd b j) hu hc
    refine (((hg.eval b).mul hm hr.low).sub (Regular.sum hr.high.le Finset.univ ht)).congr ?_
    intro x _
    dsimp only
    rw [h.lift_deriv h₁,h.mean_parts h₁]
    exact sub_eq_add_neg _ _ |>.trans (add_comm _ _)
  · intro x _
    exact (((depth_cd _ _).differentiable (by simp) x).mul
      (h.mean_diff h₁ x)).hasFDerivAt.hasFDerivWithinAt


end CapillaryLp.DiskSpace

