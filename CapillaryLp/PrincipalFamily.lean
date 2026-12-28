import CapillaryLp.LinearTangential
import CapillaryLp.PathHolder

/-! # The principal part of the linearized area density -/
noncomputable section

open Set Metric Filter Topology TauCeti
open scoped NNReal RealInnerProductSpace ContDiff

namespace CapillaryLp.DiskSpace

variable {ι : Type} {n : ℕ} {R : ℝ} {α : ℝ≥0} {x y : E n}
    {X Y Z : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] {F H : ι → E n → X} {G : ι → E n → Y}
    {V : E n → E n} {m : ℕ}

variable {d : Orders n}

open Matrix
open scoped Matrix.Norms.Elementwise

variable {A : ι → E n → DualMat n} {U W : ι → E n → ℝ} {k : ℕ}


def principalMD (k : ℕ) (p : Mat n × Mat n) : DualMat n :=
  fderiv ℝ (fun A => md k A p.2) p.1

theorem principalMD_cd (k n : ℕ) : ContDiff ℝ ∞ (principalMD (n:=n) k) := by
  refine contDiff_iff_contDiffAt.mpr fun p => ?_
  let G (q : Mat n × Mat n) (A : Mat n) := md k A q.2
  have he : ContDiffAt ℝ ∞ (Function.uncurry G) (p,p.1) :=
    md_cd contDiffAt_snd contDiffAt_fst.snd k
  exact he.fderiv (g:=Prod.fst) contDiffAt_fst (by simp)

def coeff (k : ℕ) (U W : ι → E n → ℝ) (i : ι) (x : E n) :=
  principalMD k (Hess (U i) x,Hess (W i) x)

theorem Bounded.coefficients (h : Bounded R α d (fun i => D2 (U i)))
    (hw : Bounded R α d (fun i => D2 (W i))) (k : ℕ) :
    Bounded R α d (coeff k U W) :=
  (h.matrix.prod hw.matrix).post (principalMD_cd k n)

def weightFamily (ι : Type) (n : ℕ) (_ : ι) := w (n:=n)

theorem weightFamily_smooth (i : ι) : Smooth R (weightFamily ι n i) :=
  fun _ _ => w_smooth.contDiffAt

theorem weightFamily_bound (h : RangeCondition R α) (d : Orders n) :
    Bounded R α d (fun i : ι => D2 (weightFamily ι n i)) :=
  invariant h (smooth_d (smooth_d (fun _ _ => w_smooth.contDiffAt))) d

theorem coeff_common (hk : 1 ≤ k) (hkn : k < n)
    (hu : ∀ i, Cap R (U i)) (hh : Bounded R α d (fun i => D2 (U i)))
    {δ : ℝ} (hδ : 0 < δ) (he : ∀ i x, x ∈ disk n R → δ ≤ area k (U i) x) :
    Common R α (coeff k U (weightFamily ι n)) := by
  have hR := hh.range.pos
  refine ⟨(hh.coefficients (weightFamily_bound hh.range _) k).uniform,?_,?_⟩
  · obtain ⟨K,hK,hm⟩ := hh.matrix.uniform.image_compact
    refine ⟨_,(EK.states_compact k δ hK (EK.weightSet_compact n R)).image
      (principalMD_cd k n).continuous,fun i x hx => ?_,?_⟩
    · exact ⟨(Hess (U i) x,Hess w x),⟨hm i hx,⟨x,hx,rfl⟩,
        ((hu i).Hess_posDef hx).posSemidef,he i x hx⟩,rfl⟩
    rintro _ ⟨z,hz,rfl⟩ b hb
    rw [principalMD,D_md_left hkn.le]
    exact mul_pos (by positivity) (slot_pos_weak hk hkn hz.2.2.1 (EK.weightSet_pd _ hz.2.1)
      (hδ.trans_le hz.2.2.2) hb)
  intro i x hx M
  have hm := model_cap n R
  have hn := outer_ne hR (show x ∈ outer n R from hx.ge)
  have hc := slot_mirror hn k (Hess (U i) x) (Hess (model R) x) M
  rw [Hess_mirror hR (hu i).reg (hu i).robin hx,Hess_mirror hR hm.reg hm.robin hx,
    Hess_model R] at hc
  simp only [coeff,principalMD,weightFamily,D_md_left hkn.le,hc]


end CapillaryLp.DiskSpace

