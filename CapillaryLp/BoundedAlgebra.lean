import CapillaryLp.BoundedMap

/-! # Finite-dimensional operations on bounded families -/
noncomputable section

open Set Metric Filter Topology TauCeti
open scoped NNReal RealInnerProductSpace ContDiff

namespace CapillaryLp.DiskSpace

variable {ι : Type} {n : ℕ} {R : ℝ} {α : ℝ≥0} {x y : E n}
    {X Y Z : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] {F H : ι → E n → X} {G : ι → E n → Y}
    {V : E n → E n} {m : ℕ}

variable {d : Orders n}

namespace Bounded

variable [FiniteDimensional ℝ X] {f g : ι → E n → ℝ}

theorem linear (h : Bounded R α d F) (L : X →L[ℝ] Y) :
    Bounded R α d (fun i x => L (F i x)) := h.post L.contDiff

theorem add (h : Bounded R α d F) (h' : Bounded R α d H) :
    Bounded R α d (fun i x => F i x + H i x) :=
  (h.prod h').post (g:=fun z => z.1 + z.2) (contDiff_fst.add contDiff_snd)

theorem sub (h : Bounded R α d F) (h' : Bounded R α d H) :
    Bounded R α d (fun i x => F i x - H i x) :=
  (h.prod h').post (g:=fun z => z.1 - z.2) (contDiff_fst.sub contDiff_snd)

theorem smul (h : Bounded R α d f) (h' : Bounded R α d F) :
    Bounded R α d (fun i x => f i x • F i x) :=
  (h.prod h').post (g:=fun z => z.1 • z.2) (contDiff_fst.smul contDiff_snd)

theorem mul (h : Bounded R α d f) (h' : Bounded R α d g) :
    Bounded R α d (fun i x => f i x * g i x) :=
  h.smul h'

theorem inv (h : Bounded R α d f) {c : ℝ} (hc : 0 < c)
    (hl : ∀ i, ∀ x ∈ disk n R, c ≤ f i x) : Bounded R α d (fun i x => (f i x)⁻¹) := by
  obtain ⟨K,hK,hm⟩ := h.uniform.image_compact
  exact h.map_compact (g:=fun y => y⁻¹) (hK.inter_right (isClosed_Ici (a:=c)))
    (fun i _ hx => ⟨hm i hx,hl i _ hx⟩)
    (fun _ hx => contDiffAt_id.inv (hc.trans_le hx.2).ne')

theorem divide (h : Bounded R α d f) (h' : Bounded R α d g) {c : ℝ} (hc : 0 < c)
    (hl : ∀ i, ∀ x ∈ disk n R, c ≤ g i x) : Bounded R α d (fun i x => f i x / g i x) := by
  simpa only [div_eq_mul_inv] using h.mul (h'.inv hc hl)

theorem sum {J : Type} {T : J → ι → E n → X} (h : RangeCondition R α)
    (s : Finset J) (ht : ∀ j, Bounded R α d (T j)) :
    Bounded R α d (fun i x => ∑ j ∈ s, T j i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using invariant (ι:=ι) (f:=fun _ => (0:X)) h (fun _ _ => contDiffAt_const) d
  | @insert a s ha ih => simpa only [Finset.sum_insert ha] using (ht a).add ih

variable [FiniteDimensional ℝ Y] {L : ι → E n → X →L[ℝ] Y}

theorem ap (h : Bounded R α d L) (hx : Bounded R α d F) :
    Bounded R α d (fun i x => L i x (F i x)) :=
  (h.prod hx).post (g:=fun z => z.1 z.2) (contDiff_fst.clm_apply contDiff_snd)

theorem eval (h : Bounded R α d L) (a : X) :
    Bounded R α d (fun i x => L i x a) :=
  h.post (g:=fun z => z a) (contDiff_id.clm_apply contDiff_const)

theorem clm (h : RangeCondition R α) (he : ∀ a, Bounded R α d (fun i x => L i x a)) :
    Bounded R α d L := by
  let b := Module.finBasis ℝ X
  let e (j : Fin (Module.finrank ℝ X)) := (b.coord j).toContinuousLinearMap
  let S (j : Fin (Module.finrank ℝ X)) := fun i x => (e j).smulRight (L i x (b j))
  have hs (j : Fin (Module.finrank ℝ X)) : Bounded R α d (S j) := by
    exact (he (b j)).linear (ContinuousLinearMap.smulRightL ℝ ℝ ℝ X Y (e j))
  refine (sum h Finset.univ hs).eq ?_
  intro i x
  apply ContinuousLinearMap.ext
  intro z
  change ContinuousLinearMap.apply ℝ Y z (∑ j, S j i x) = _
  rw [map_sum]
  have hb := congrArg (L i x) (b.sum_repr z)
  rw [map_sum] at hb
  simp_rw [map_smul] at hb
  exact hb

end Bounded

end CapillaryLp.DiskSpace

