import CapillaryLp.PrincipalFamily

/-! # A differentiated equation for the Hessian -/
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


def linearHess (A : ι → E n → DualMat n) (V : E n → E n) (U : ι → E n → ℝ)
    (i : ι) (x : E n) := A i x (matOf n (D3 (U i) x (V x)))

theorem linearHess_smooth (hA : ∀ i, Smooth R (A i)) (hV : Smooth R V)
    (hu : ∀ i, Smooth R (U i)) (i : ι) : Smooth R (linearHess A V U i) :=
  fun x hx => (hA i _ hx).clm_apply ((matOf n).contDiff.contDiffAt.comp x
    (field_smooth hV (fun j => smooth_d (smooth_d (hu j))) i _ hx))

theorem area_derivative (hkn : k ≤ n) (hu : ∀ i, Smooth R (U i)) (i : ι)
    (hx : x ∈ disk n R) (V : E n → E n) :
    linearHess (coeff k U (weightFamily ι n)) V U i x =
      fieldD V (fun j => area k (U j)) i x -
      coeff (n-k) (weightFamily ι n) U i x (fderiv ℝ (Hess w) x (V x)) := by
  have hh : ContDiffAt ℝ 3 (U i) x := (hu i _ hx).of_le (by simp)
  simp only [linearHess,fieldD,coeff,principalMD,weightFamily,D_area hh hkn,
    D_md_left hkn,D_md_left (Nat.sub_le n k),D_Hess hh,add_sub_cancel_right]

theorem area_linearHess (hkn : k ≤ n) (hu : ∀ i, Smooth R (U i))
    (hV : Smooth R V) (hh : Bounded R α d (fun i => D2 (U i)))
    (hs : Bounded R α d (fieldD V (fun j => area k (U j)))) :
    Bounded R α d (linearHess (coeff k U (weightFamily ι n)) V U) := by
  have hw := weightFamily_bound (ι:=ι) hh.range d
  have ht : Smooth R (Hess (w (n:=n))) := by
    intro x hx
    have hc : (Hess (w (n:=n))) = (matOf n) ∘ (D2 w) :=
      funext fun _ => (matOf_Hess _ _).symm
    rw [hc]
    exact (matOf n).contDiff.contDiffAt.comp x (smooth_d (smooth_d
      (show Smooth R (w (n:=n)) from fun _ _ => w_smooth.contDiffAt)) _ hx)
  have he := invariant (ι:=ι) hh.range (f:=fun y => fderiv ℝ (Hess w) y (V y))
    (fun _ hx => (smooth_d ht _ hx).clm_apply (hV _ hx)) d
  exact (hs.sub (Bounded.ap (X:=Mat n) (Y:=ℝ) (hw.coefficients hh (n-k)) he)).congr
    (linearHess_smooth (hh.coefficients hw k).smooth hV hu)
    (fun i _ hx => (area_derivative hkn hu i hx V).symm)

theorem trace_linearHess (hV : Smooth R V) (hu : ∀ i, Smooth R (U i))
    (ha : Bounded R α d A) (hg : Bounded R α d (fun i => fderiv ℝ (U i)))
    (hh : Bounded R α d (fun i => D2 (U i))) (hl : Bounded R α d (linearHess A V U)) :
    Bounded R α d (principalTrace A (fieldD V U)) := by
  have hc := (comm_bound hV hu hg hh).linear (matOf n)
  refine (hl.add (Bounded.ap (X:=Mat n) (Y:=ℝ) ha hc)).eq ?_
  intro i x
  change A i x (matOf n (D3 (U i) x (V x))) +
    A i x (matOf n (comm V U i x)) = A i x (Hess (fieldD V U i) x)
  rw [comm,map_sub,matOf_Hess,map_sub]
  change A i x (matOf n (D3 (U i) x (V x))) + (_ - A i x (matOf n (D3 (U i) x (V x)))) = _
  ring

structure HighInput (R : ℝ) (k : ℕ) (α : ℝ≥0) (U : ι → E n → ℝ) : Prop where
  range : RangeCondition R α
  low : 1 ≤ k
  high : k < n
  cap : ∀ i, Cap R (U i)
  smooth : ∀ i, Smooth R (U i)
  value : Uniform α U (disk n R)
  grad : Uniform α (fun i => fderiv ℝ (U i)) (disk n R)
  hess : Uniform α (fun i => D2 (U i)) (disk n R)
  level : ∃ δ > 0, ∀ i x, x ∈ disk n R → δ ≤ area k (U i) x
  rhs : ∀ d, Bounded R α d U → Bounded R α d (fun i => area k (U i))

theorem HighInput.common (h : HighInput R k α U) :
    Common R α (coeff k U (weightFamily ι n)) := by
  obtain ⟨_,hδ,he⟩ := h.level
  exact coeff_common (d:=.base) h.low h.high h.cap
    ⟨h.range,fun i => smooth_d (smooth_d (h.smooth i)),h.hess⟩ hδ he


end CapillaryLp.DiskSpace

