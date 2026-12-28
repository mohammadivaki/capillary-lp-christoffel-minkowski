import CapillaryLp.Tangential
import CapillaryLp.FieldCalc

/-! # Bounds for the commutator of a vector field with the Hessian -/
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

theorem field_first [FiniteDimensional ℝ X] (hV : Smooth R V)
    (hf : ∀ i, Smooth R (F i)) (hg : Bounded R α d (fun i => fderiv ℝ (F i)))
    (hh : Bounded R α d (fun i => D2V (F i))) :
    Bounded R α d (fun i => fderiv ℝ (fieldD V F i)) := by
  apply Bounded.clm hg.range
  intro b
  have hb : Smooth R (fun x => fderiv ℝ V x b) :=
    fun _ hx => (smooth_d hV _ hx).clm_apply contDiffAt_const
  refine ((hg.clm_var hb).add ((hh.eval b).clm_var hV)).congr ?_ ?_
  · exact fun i _ hx => (smooth_d (field_smooth hV hf i) _ hx).clm_apply contDiffAt_const
  · intro i x hx
    exact (D_field ((hf i x hx).of_le (by simp)) ((hV x hx).differentiableAt (by simp)) b).symm

def comm (V : E n → E n) (U : ι → E n → ℝ) (i : ι) (x : E n) :=
  D2 (fieldD V U i) x - fieldD V (fun j => D2 (U j)) i x

theorem comm_eq (hV : Smooth R V) (hu : ∀ i, Smooth R (U i))
    (i : ι) (hx : x ∈ disk n R) (a b : E n) :
    comm V U i x a b = D2 (U i) x a (fderiv ℝ V x b) + D2 (U i) x b (fderiv ℝ V x a) +
      fderiv ℝ (U i) x (D2V V x a b) := by
  change D2 (fun y => fderiv ℝ (U i) y (V y)) x a b - D3 (U i) x (V x) a b = _
  rw [D2_field ((hu i x hx).of_le (by simp)) ((hV x hx).of_le (by simp)),add_sub_cancel_left]

theorem comm_smooth (hV : Smooth R V) (hu : ∀ i, Smooth R (U i)) (i : ι) :
    Smooth R (comm V U i) :=
  fun _ hx => (smooth_d (smooth_d (field_smooth hV hu i)) _ hx).sub
    (field_smooth hV (fun j => smooth_d (smooth_d (hu j))) i _ hx)

theorem comm_bound (hV : Smooth R V) (hu : ∀ i, Smooth R (U i))
    (hg : Bounded R α d (fun i => fderiv ℝ (U i))) (hh : Bounded R α d (fun i => D2 (U i))) :
    Bounded R α d (comm V U) := by
  apply Bounded.clm hg.range
  intro a
  apply Bounded.clm hg.range
  intro b
  have ha (a : E n) : Smooth R (fun x => fderiv ℝ V x a) :=
    fun _ hx => (smooth_d hV _ hx).clm_apply contDiffAt_const
  have hb : Smooth R (fun x => D2V V x a b) :=
    fun _ hx => ((smooth_d (smooth_d hV) _ hx).clm_apply contDiffAt_const).clm_apply contDiffAt_const
  refine ((((hh.eval a).clm_var (ha b)).add ((hh.eval b).clm_var (ha a))).add
    (hg.clm_var hb)).congr ?_ (fun i _ hx => (comm_eq hV hu i hx a b).symm)
  exact fun i _ hx => ((comm_smooth hV hu i _ hx).clm_apply contDiffAt_const).clm_apply
    contDiffAt_const

theorem field_second (hV : Smooth R V) (hu : ∀ i, Smooth R (U i))
    (hg : Bounded R α d (fun i => fderiv ℝ (U i))) (hh : Bounded R α d (fun i => D2 (U i)))
    (hf : Bounded R α d (fun i => D2 (fieldD V U i))) :
    Bounded R α d (fieldD V (fun i => D2 (U i))) := by
  refine (hf.sub (comm_bound hV hu hg hh)).eq ?_
  intro i x
  exact sub_sub_cancel _ _

end CapillaryLp.DiskSpace

