import CapillaryLp.LLNDiskOperator

/-! # The pointwise formulas on even functions and their traces -/
noncomputable section

open Set Metric Filter Topology TauCeti
open scoped NNReal RealInnerProductSpace ContDiff

namespace CapillaryLp.DiskSpace

variable {ι : Type} {n : ℕ} {R : ℝ} {α : ℝ≥0} {x y : E n}
    {X Y Z : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {f f' : E n → X} {g : E n → Y} {D : E n → E n →L[ℝ] X} {m j : ℕ}
    {u v : E n → ℝ} {a b : E n}

open HolderModel
open scoped Matrix.Norms.Elementwise

namespace LLN

variable {B : HolderModel n R α m ℝ} {M : HolderModel n R α 4 ℝ}
    {N : HolderModel n R α 2 ℝ} {H : HolderModel n R α 3 ℝ}
    {G : HolderModel n R α 0 ℝ} {L : HolderModel n R α 1 ℝ}
    {d t : ℝ} {A : E n → DualMat n} {β : E n → E n}

theorem J_same (hR : 0 < R) (hu : C2 R u) (hv : C2 R v) (he : EvenOn R u)
    (h : EqOn u v (disk n R)) (hx : x ∈ disk n R) : J R u u x = J R v v x := by
  have hh : EqOn (reflect u) v (disk n R) := fun _ hz => (he _ hz).trans (h hz)
  exact (J_even hR hu he hu he hx).symm.trans (J_reflect hR hu hv hh hu hv hh hx).symm

theorem P_same (hR : 0 < R) (hA : ∀ z ∈ disk n R, A (-z) = A z)
    (hu : C4 R u) (hv : C4 R v) (he : EvenOn R u) (h : EqOn u v (disk n R))
    (hx : x ∈ disk n R) (d t : ℝ) :
    P R A (fun z => d • z) t u x = P R A (fun z => d • z) t v x := by
  have hb : ∀ z ∈ disk n R, d • -z = -(d • z) := fun _ _ => smul_neg _ _
  have hh : EqOn (reflect u) v (disk n R) := fun _ hz => (he _ hz).trans (h hz)
  exact (P_even hR hA (β:=fun z => d • z) hb hu he hx t).symm.trans
    (P_reflect hR hA (β:=fun z => d • z) hb hu hv hh hx t).symm

theorem rep2 (hr : RangeCondition R α) (s : N.Even) : C2 R (rep N hr s) :=
  fun _ _ => (rep_cd hr s).contDiffAt

theorem rep3 (hr : RangeCondition R α) (s : H.Even) : C3 R (rep H hr s) :=
  fun _ _ => (rep_cd hr s).contDiffAt

theorem rep4 (hr : RangeCondition R α) (s : M.Even) : C4 R (rep M hr s) :=
  fun _ _ => (rep_cd hr s).contDiffAt

theorem J_add (hr : RangeCondition R α) (s v : B.Even) (h : 2 ≤ m)
    (c : ℝ) (hx : x ∈ disk n R) :
    let F (z : B.Even) := J R (rep B hr z) (rep B hr z) x
    F (s + c • v) = F s + c • F v := by
  have hc (z : B.Even) : C2 R (rep B hr z) :=
    fun _ _ => ((rep_cd hr z).of_le (by exact_mod_cast h)).contDiffAt
  have hv : C2 R (rep B hr s + c • rep B hr v) :=
    fun _ hy => (hc s _ hy).add ((hc v _ hy).const_smul c)
  exact (J_same hr.pos (hc _) hv (rep_even hr _) (rep_add hr s v c) hx).trans
    (J_linear (hc s _ hx) (hc v _ hx) (hc s _ hx) (hc v _ hx) R c)

theorem P_add (hr : RangeCondition R α) (hA : ∀ z ∈ disk n R, A (-z) = A z)
    (s v : M.Even) (c d t : ℝ) (hx : x ∈ disk n R) :
    let F (z : M.Even) := P R A (fun x => d • x) t (rep M hr z) x
    F (s + c • v) = F s + c • F v := by
  have hv : C4 R (rep M hr s + c • rep M hr v) :=
    fun _ hy => (rep4 hr s _ hy).add ((rep4 hr v _ hy).const_smul c)
  exact (P_same hr.pos hA (rep4 hr _) hv (rep_even hr _) (rep_add hr s v c) hx d t).trans
    (P_linear (rep4 hr s _ hx) (rep4 hr v _ hx) R A _ t c)

end LLN

end CapillaryLp.DiskSpace
