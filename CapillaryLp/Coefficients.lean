import CapillaryLp.CurvatureDerivative

/-! # The coefficients and the ellipticity of the derivative -/
noncomputable section

open Set Metric Filter Topology TauCeti
open scoped NNReal RealInnerProductSpace ContDiff

namespace CapillaryLp.DiskSpace

variable {n : ℕ} {R : ℝ} {α β : ℝ≥0} {x y : E n}

open Matrix
open scoped Matrix.Norms.Elementwise

variable {k : ℕ} {a : ℝ} {w₀ u v : Solution n R α} {z : Argument n R α}

abbrev CoeffData (n : ℕ) := ℝ × Mat n × Mat n
def coeffData (z : Argument n R α) (x : E n) : CoeffData n :=
  (lift z.2 x,Hess (lift z.2) x,Hess (lift z.1.2) x)

def leading (k : ℕ) (a : ℝ) (d : CoeffData n) : DualMat n :=
  d.1 ^ (-a) • fderiv ℝ (fun A => md k A d.2.2) d.2.1
def orderZero (k : ℕ) (a : ℝ) (d : CoeffData n) :=
  d.1 ^ (-a) * (a * (md k d.2.1 d.2.2 / d.1))

theorem lift_holds (u : Solution n R α) : Holds α (lift u) (disk n R) :=
  ⟨_,(raw_holder _).congr (lift_in u).symm⟩

theorem D2_holds (hR : 0 < R) (u : Solution n R α) : Holds α (D2 (lift u)) (disk n R) :=
  ⟨_,(raw_holder _).congr (second_in hR u).symm⟩

theorem Hess_holds (hR : 0 < R) (u : Solution n R α) : Holds α (Hess (lift u)) (disk n R) :=
  ((D2_holds hR u).clm (matOf n)).congr (fun _ _ => matOf_Hess _ _)

theorem coeff_holds (hR : 0 < R) (z : Argument n R α) :
    Holds α (coeffData z) (disk n R) :=
  (lift_holds _).prod ((Hess_holds hR _).prod (Hess_holds hR _))

theorem md_partial_cd (k : ℕ) (d : Mat n × Mat n) :
    ContDiffAt ℝ 1 (fun p : Mat n × Mat n => fderiv ℝ (fun A => md k A p.2) p.1) d := by
  let G (p : Mat n × Mat n) (A : Mat n) := md k A p.2
  have he : ContDiffAt ℝ 2 (Function.uncurry G) (d,d.1) :=
    md_cd contDiffAt_snd contDiffAt_fst.snd k
  exact he.fderiv (g:=Prod.fst) contDiffAt_fst (by norm_num : (1:WithTop ℕ∞) + 1 ≤ 2)

private theorem scalar_cd {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] {f : X → ℝ} {g : X → Y} {p : X}
    (hf : ContDiffAt ℝ 1 f p) (hg : ContDiffAt ℝ 1 g p) :
    ContDiffAt ℝ 1 (fun z => f z • g z) p := hf.smul hg

theorem leading_cd (k : ℕ) (a : ℝ) {d : CoeffData n} (hd : 0 < d.1) :
    ContDiffAt ℝ 1 (leading k a) d := by
  have hf : ContDiffAt ℝ 1 (fun p : CoeffData n => p.1 ^ (-a)) d :=
    contDiffAt_fst.rpow contDiffAt_const hd.ne'
  exact scalar_cd (Y:=DualMat n) hf ((md_partial_cd k d.2).comp d contDiffAt_snd)

theorem orderZero_cd (k : ℕ) (a : ℝ) {d : CoeffData n} (hd : 0 < d.1) :
    ContDiffAt ℝ 1 (orderZero k a) d :=
  (contDiffAt_fst.rpow contDiffAt_const hd.ne').mul
    (contDiffAt_const.mul ((md_cd contDiffAt_snd.fst contDiffAt_snd.snd k).div contDiffAt_fst hd.ne'))

theorem leading_apply (hk : k ≤ n) (a : ℝ) (d : CoeffData n) (M : Mat n) :
    leading k a d M = d.1 ^ (-a) * ((k:ℝ) * slot k d.2.1 d.2.2 M) := by
  simp [leading,D_md_left hk]

theorem derivative_represents (hR : 0 < R) (hα : 0 < α) (hk : 1 ≤ k) (hkn : k < n)
    (hu : Cap R (lift z.2)) (hp : Pos z.2) (hw : Cap R (lift z.1.2)) :
    Represents (derivative k z) (leading k z.1.1 ∘ coeffData z)
      (orderZero k z.1.1 ∘ coeffData z) := by
  refine ⟨⟨?_,?_,?_⟩,?_,?_⟩
  · exact (coeff_holds hR z).comp (g:=leading k z.1.1) hα (disk_compact n R)
      (fun _ hx => leading_cd _ _ (hp _ hx))
  · intro x hx b hb
    rw [Function.comp_apply,leading_apply hkn.le]
    exact mul_pos (Real.rpow_pos_of_pos (hp _ hx) _)
      (mul_pos (by positivity) (slot_pos_outer hk hkn (hu.Hess_posDef hx) (hw.Hess_posDef hx) hb))
  · intro x hx M
    have hn := outer_ne hR (show x ∈ outer n R from hx.ge)
    have he := slot_mirror hn k (Hess (lift z.2) x) (Hess (lift z.1.2) x) M
    rw [Hess_mirror hR hu.reg (lift_robin hR _) hx,Hess_mirror hR hw.reg (lift_robin hR _) hx] at he
    simp only [Function.comp_apply,leading_apply hkn.le,coeffData,he]
  · exact (coeff_holds hR z).comp (g:=orderZero k z.1.1) hα (disk_compact n R)
      (fun _ hx => orderZero_cd _ _ (hp _ hx))
  · intro v x hx
    rw [derivative_raw hR hkn.le hp v hx,Function.comp_apply,Function.comp_apply,leading_apply hkn.le]
    simp only [variation,mixedVariation,mixedHess,orderZero,coeffData]
    ring

end CapillaryLp.DiskSpace

