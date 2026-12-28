import CapillaryLp.LLNClassical

/-! # Restriction of the classical isomorphisms to even functions -/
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

theorem robin_even (hr : RangeCondition R α) (hn : 0 < n)
    (hs : RobinSolvable n R α) (f : G.Even) (g : L.Boundary) :
    ∃ u, Regular R α 2 u ∧ C2 R u ∧ EvenOn R u ∧ EqOn (S₁ u) (G.function f) (disk n R) ∧
      ∀ x : Rim n R, S₂ R u x = L.boundaryAt x g := by
  obtain ⟨v,hv,he,hg⟩ := L.boundary_rep g
  obtain ⟨u,h₁,h₂,hi,hb⟩ := hs _ _ (G.function_reg f) hv
  refine ⟨u,h₁,h₂,?_,hi,fun x => (hb _ x.2).trans (hg x).symm⟩
  have hh (x : E n) (hx : x ∈ disk n R) := J_reflect hr.pos h₂ (reflect_c2 h₂) (fun _ _ => rfl)
    h₂ (reflect_c2 h₂) (fun _ _ => rfl) hx
  intro x hx
  apply S_injective hn hr.pos (reflect_c2 h₂) h₂ _ _ hx
  · intro z hz
    exact (congrArg Prod.fst (hh z hz)).trans
      ((hi (show -z ∈ disk n R by simpa using hz)).trans ((G.parity f z hz).trans (hi hz).symm))
  intro z hz
  have hm := mem_disk.mpr hz.le
  exact (congrArg (fun z : ℝ × ℝ × ℝ => z.2.1) (hh z hm)).trans
    ((hb (-z) (by rwa [norm_neg])).trans ((he _ hm).trans (hb z hz).symm))

theorem surface_even (H : HolderModel n R α 3 ℝ) (hr : RangeCondition R α)
    (ht : SurfaceSolvable n R α) (h : L.Boundary) :
    ∃ (y : H.Boundary) (u : E n → ℝ), C2 R u ∧ (∀ x : Rim n R, H.boundaryAt x y = u x) ∧
      ∀ x : Rim n R, T R u x = L.boundaryAt x h := by
  obtain ⟨v,hv,he,hg⟩ := L.boundary_rep h
  obtain ⟨u,h₁,h₂,hb⟩ := ht _ hv
  have hh (z : E n) (hz : ‖z‖ = R) : u (-z) = u z := by
    refine T_injective hr.pos (reflect_c2 h₂.c2) h₂.c2 ?_ hz
    intro x hx
    have hm := mem_disk.mpr hx.le
    have hd := J_reflect hr.pos h₂.c2 (reflect_c2 h₂.c2) (fun _ _ => rfl)
      h₂.c2 (reflect_c2 h₂.c2) (fun _ _ => rfl) hm
    exact (congrArg (fun z : ℝ × ℝ × ℝ => z.2.2) hd).trans
      ((hb (-x) (by rwa [norm_neg])).trans ((he _ hm).trans (hb x hx).symm))
  have hm := ((UniformRegular.fixed (ι:=Unit) h₁ hr.low).symmetric).regular ()
  obtain ⟨y,hy⟩ := H.of_even hr.low hm (fun x _ => by simp [evenPart,add_comm])
  refine ⟨H.trace y,u,h₂.c2,?_,fun x => (hb _ x.2).trans (hg x).symm⟩
  intro x
  rw [boundaryAt_trace,atRim_apply,hy (mem_disk.mpr x.2.le)]
  simp only [evenPart,hh _ x.2]
  ring

theorem J_iso (hr : RangeCondition R α) (hn : 0 < n) (hs : RobinSolvable n R α)
    (ht : SurfaceSolvable n R α) {D : Input N H →L[ℝ] Output G L} (hD : IsJ D) :
    D.IsInvertible := by
  apply ContinuousLinearMap.isInvertible_iff_bijective.mpr
  refine ⟨J_inj hr hn hD,?_⟩
  rintro ⟨f,g,h⟩
  obtain ⟨u,hu,hc,he,hi,hb⟩ := robin_even hr hn hs f g
  obtain ⟨w,hw⟩ := N.of_even hr.low hu he
  obtain ⟨y,v,hv,hy,ht'⟩ := surface_even H hr ht h
  exact ⟨(w,y),output_ext hr.pos ((hD.first w y u hc hw).trans hi)
    (fun x => Prod.ext ((hD.second w y u hc hw x).trans (hb x))
      ((hD.third w y v hv hy x).trans (ht' x)))⟩

theorem P_inj (hr : RangeCondition R α) (hs : FourthSolvable R α A β t)
    {D : M.Even →L[ℝ] Output G L} (hD : IsP A β t D) : Function.Injective D := by
  intro s v he
  apply M.ext_even hr.pos
  refine (rep_eq hr s).trans (EqOn.trans ?_ (rep_eq hr v).symm)
  refine hs.unique _ _ (rep_regular hr s) (rep_regular hr v) (rep4 hr s) (rep4 hr v) ⟨?_,?_⟩
  · intro x hx
    exact (hD.first s _ (rep4 hr s) (rep_eq hr s) hx).symm.trans
      (by rw [he]; exact hD.first v _ (rep4 hr v) (rep_eq hr v) hx)
  intro x hx
  exact (hD.boundary s _ (rep4 hr s) (rep_eq hr s) ⟨x,hx⟩).symm.trans
    (by rw [he]; exact hD.boundary v _ (rep4 hr v) (rep_eq hr v) _)

theorem P_iso (hr : RangeCondition R α) (ha : ∀ z ∈ disk n R, A (-z) = A z)
    (hβ : ∀ z ∈ disk n R, β (-z) = -β z) (hs : FourthSolvable R α A β t)
    {D : M.Even →L[ℝ] Output G L} (hD : IsP A β t D) : D.IsInvertible := by
  apply ContinuousLinearMap.isInvertible_iff_bijective.mpr
  refine ⟨P_inj hr hs hD,?_⟩
  rintro ⟨f,g,h⟩
  obtain ⟨v,hv,ev,hg⟩ := L.boundary_rep g
  obtain ⟨w,hw,ew,hh⟩ := L.boundary_rep h
  obtain ⟨u,hu,hc,hi,hb⟩ := hs.onto _ _ _ (G.function_reg f) hv hw
  have he (z : E n) (hz : z ∈ disk n R) :=
    P_reflect hr.pos ha hβ hc (reflect_c4 hc) (fun _ _ => rfl) hz t
  have hp : EvenOn R u := by
    refine fun _ hx => hs.unique (reflect u) u (reflect_regular hr hu) hu
      (reflect_c4 hc) hc ⟨?_,?_⟩ hx
    · intro z hz
      rw [he z hz,hi _ (by simpa using hz : -z ∈ disk n R),hi _ hz]
      exact G.parity f z hz
    intro z hz
    have hm := mem_disk.mpr hz.le
    rw [he z hm,hb _ (by simpa using hz : ‖-z‖ = R),hb _ hz]
    exact Prod.ext (ev _ hm) (ew _ hm)
  obtain ⟨s,hs'⟩ := M.of_even hr.low hu hp
  refine ⟨s,output_ext hr.pos ((hD.first s _ hc hs').trans (fun _ hx => hi _ hx)) ?_⟩
  intro x
  exact (hD.boundary s _ hc hs' x).trans
    ((hb x x.2).trans (Prod.ext (hg x).symm (hh x).symm))

end LLN

end CapillaryLp.DiskSpace
