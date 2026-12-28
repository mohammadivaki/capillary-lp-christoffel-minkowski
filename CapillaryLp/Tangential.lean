import CapillaryLp.BoundedAlgebra

/-! # Tangential and ordinary differentiation of smooth families -/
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

def tang (n : ℕ) (R : ℝ) : ℕ → Orders n
  | 0 => .base
  | m+1 => .next (Tangent R) (tang n R m)

def orders (n : ℕ) (R : ℝ) : ℕ → Orders n
  | 0 => .all (tang n R)
  | m+1 => .next (fun V => ∃ a : E n, V = fun _ => a) (orders n R m)

theorem Bounded.lower (h : Bounded R α (tang n R (m+1)) F) : Bounded R α (tang n R m) F :=
  h.1

theorem Bounded.tangent (h : Bounded R α (tang n R (m+1)) F) (hv : Tangent R V) :
    Bounded R α (tang n R m) (fieldD V F) := h.2 V hv.reg hv

theorem Bounded.down (h : Bounded R α (orders n R (m+1)) F) : Bounded R α (orders n R m) F :=
  h.1

theorem Bounded.fixed (h : Bounded R α (orders n R (m+1)) F) (a : E n) :
    Bounded R α (orders n R m) (fixedD a F) := h.2 _ (fun _ _ => contDiffAt_const) ⟨a,rfl⟩

theorem Bounded.regular [FiniteDimensional ℝ X] (h : Bounded R α (orders n R (m+1)) F) :
    Bounded R α (orders n R m) (fun i => fderiv ℝ (F i)) :=
  Bounded.clm h.range h.fixed

theorem upgrade (h : Bounded R α (orders n R m) F)
    (hd : ∀ a, Bounded R α (orders n R m) (fixedD a F)) :
    Bounded R α (orders n R (m+1)) F := by
  refine ⟨h,?_⟩
  rintro _ _ ⟨a,rfl⟩
  exact hd a

theorem tangential_up [FiniteDimensional ℝ X] (hf : ∀ i, Smooth R (F i))
    (h : Uniform α F (disk n R))
    (hg : Bounded R α (tang n R m) (fun i => fderiv ℝ (F i))) :
    Bounded R α (tang n R (m+1)) F := by
  have hh : Bounded R α (tang n R m) F := by
    induction m with
    | zero => exact ⟨hg.range,hf,h⟩
    | succ m ih => exact ⟨ih hg.lower,fun V hV _ => hg.lower.ap (invariant hg.range hV _)⟩
  exact ⟨hh,fun V hV _ => hg.ap (invariant hg.range hV _)⟩

theorem Bounded.matrix (h : Bounded R α d (fun i => D2 (U i))) :
    Bounded R α d (fun i => Hess (U i)) :=
  (h.linear (matOf n)).eq fun _ _ => matOf_Hess _ _

theorem Bounded.trace (h : Bounded R α d A) (hh : Bounded R α d (fun i => D2 (U i))) :
    Bounded R α d (principalTrace A U) :=
  Bounded.ap (X:=Mat n) (Y:=ℝ) h hh.matrix

theorem Bounded.position (h : RangeCondition R α) (d : Orders n) :
    Bounded R α d (fun _ : ι => (id : E n → E n)) :=
  invariant h (fun _ _ => contDiffAt_id) d

theorem Bounded.clm_var [FiniteDimensional ℝ X] [FiniteDimensional ℝ Y]
    {L : ι → E n → X →L[ℝ] Y} {a : E n → X} (hl : Bounded R α d L)
    (ha : Smooth R a) : Bounded R α d (fun i x => L i x (a x)) :=
  hl.ap (invariant hl.range ha d)

end CapillaryLp.DiskSpace

