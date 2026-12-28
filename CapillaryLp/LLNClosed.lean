import CapillaryLp.LLNShift
import CapillaryLp.ClosedLimit

/-! # Uniform Hölder bounds for the limiting coefficients -/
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

section

variable {F : ι → E n → X} {A' : ι → ℕ → E n → X}

omit [NormedSpace ℝ X] in
theorem uniform_limit_family
    (hu : Uniform α (fun i : ι × ℕ => A' i.1 i.2) (disk n R))
    (hf : ∀ i x, x ∈ disk n R → Tendsto (fun j => A' i j x) atTop (𝓝 (F i x))) :
    Uniform α F (disk n R) := by
  obtain ⟨K,C,h⟩ := hu
  refine ⟨K,C,fun i => ⟨HolderOnWith.of_dist_le (fun x hx y hy => ?_),fun x hx => ?_⟩⟩
  · exact le_of_tendsto ((hf i x hx).dist (hf i y hy))
      (Eventually.of_forall fun j => (h (i,j)).1.dist_le hx hy)
  exact le_of_tendsto (hf i x hx).norm (Eventually.of_forall fun j => (h (i,j)).2 x hx)

theorem reindex {κ : Type} (hu : UniformRegular R α m F) (e : κ → ι) :
    UniformRegular R α m (fun i => F (e i)) := by
  have hh : Uniform α (fun i => F (e i)) (disk n R) := by
    obtain ⟨K,C,h⟩ := hu.uniform
    exact ⟨K,C,fun i => h (e i)⟩
  induction m generalizing X with
  | zero => exact hh
  | succ m ih =>
    obtain ⟨_,L,hL,h⟩ := hu
    obtain ⟨K,C,hb⟩ := hL.uniform
    exact ⟨hh,_,ih hL ⟨K,C,fun i => hb (e i)⟩,fun i => h (e i)⟩

theorem regular_limit_family [FiniteDimensional ℝ X] (hr : RangeCondition R α)
    (hu : UniformRegular R α m (fun i : ι × ℕ => A' i.1 i.2))
    (hf : ∀ i x, x ∈ disk n R → Tendsto (fun j => A' i j x) atTop (𝓝 (F i x))) :
    UniformRegular R α m F := by
  induction m generalizing X with
  | zero => exact uniform_limit_family hu hf
  | succ m ih =>
    obtain ⟨hb,L,hL,hd⟩ := hu
    have hh (i : ι) := ((reindex hL (fun j : ℕ => (i,j))).uniform).subseq hr.low
    choose g w hw hd' using hh
    refine ⟨uniform_limit_family hb hf,g,?_,?_⟩
    · exact ih (A':=fun i j => L (i,w i j)) (reindex hL (fun p : ι × ℕ => (p.1,w p.1 p.2)))
        (fun i _ hx => (hd' i).tendsto_at hx)
    intro i x hx
    exact (disk_convex n R).hasFDerivWithinAt_of_tendstoLocallyUniformlyOn
      (hd' i).tendstoLocallyUniformlyOn (fun j => hd (i,w i j))
      (fun z hz => (hf i z hz).comp (hw i).tendsto_atTop) hx

end

theorem coefficients_closed {Y : Type} {S : Set Y} {a : Y → Coeff n R α}
    (hr : RangeCondition R α) (ha : UniformRegular R α 2 (fun i : S => coeff (a i.val))) :
    UniformRegular R α 2 (fun i : closure (a '' S) => coeff i.val) := by
  let I := closure (a '' S)
  choose g hg ht using fun i : I => mem_closure_iff_seq_limit.mp i.property
  choose v hv he using fun i j => hg i j
  have hh := reindex ha (fun i : I × ℕ => ⟨v i.1 i.2,hv _ _⟩)
  refine @regular_limit_family I n R α (DualMat n) _ _ 2 (fun i : I => coeff i.val) (fun i j => coeff (a (v i j)))
    (inferInstanceAs (FiniteDimensional ℝ (DualMat n))) hr hh ?_
  intro i x hx
  simp_rw [he]
  exact ((coeff_continuous x hx).tendsto _).comp (ht i)

end LLN

end CapillaryLp.DiskSpace
