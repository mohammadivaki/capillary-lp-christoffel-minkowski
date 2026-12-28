import CapillaryLp.LLNComponents

/-! # The shifted operator and the two auxiliary operators on even Hölder spaces -/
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

abbrev Input (N : HolderModel n R α 2 ℝ) (H : HolderModel n R α 3 ℝ) :=
  N.Even × H.Boundary

abbrev Output (G : HolderModel n R α 0 ℝ) (L : HolderModel n R α 1 ℝ) :=
  G.Even × L.Boundary × L.Boundary

def edge (z : Output G L) (x : Rim n R) :=
  (L.boundaryAt x z.2.1,L.boundaryAt x z.2.2)

theorem output_ext (hR : 0 < R) {z z' : Output G L}
    (h : EqOn (G.function z.1) (G.function z'.1) (disk n R))
    (e : ∀ x, edge z x = edge z' x) : z = z' :=
  Prod.ext (G.ext_even hR h) (Prod.ext (L.boundary_ext fun x => congrArg Prod.fst (e x))
    (L.boundary_ext fun x => congrArg Prod.snd (e x)))

structure IsJ (D : Input N H →L[ℝ] Output G L) : Prop where
  first : ∀ y h (u : E n → ℝ), C2 R u → EqOn (N.function y) u (disk n R) →
    EqOn (G.function (D (y,h)).1) (S₁ u) (disk n R)
  second : ∀ y h (u : E n → ℝ), C2 R u → EqOn (N.function y) u (disk n R) →
    ∀ x : Rim n R, L.boundaryAt x (D (y,h)).2.1 = S₂ R u x
  third : ∀ y h (u : E n → ℝ), C2 R u → (∀ x : Rim n R, H.boundaryAt x h = u x) →
    ∀ x : Rim n R, L.boundaryAt x (D (y,h)).2.2 = T R u x

structure IsP (A : E n → DualMat n) (β : E n → E n) (t : ℝ)
    (D : M.Even →L[ℝ] Output G L) : Prop where
  first : ∀ s u, C4 R u → EqOn (M.function s) u (disk n R) →
    EqOn (G.function (D s).1) (P₁ A t u) (disk n R)
  boundary : ∀ s u, C4 R u → EqOn (M.function s) u (disk n R) →
    ∀ x : Rim n R, edge (D s) x = (P R A β t u x).2

theorem trace_rep (hr : RangeCondition R α) (s : B.Even) (x : Rim n R) :
    B.boundaryAt x (B.trace s) = rep B hr s x :=
  (B.atRim_apply x s).trans (rep_eq hr s (mem_disk.mpr x.2.le))

theorem T_trace (H : HolderModel n R α 3 ℝ) (L : HolderModel n R α 1 ℝ)
    (hr : RangeCondition R α) :
    ∃ B : H.Boundary →L[ℝ] L.Boundary, ∀ h (u : E n → ℝ), C2 R u →
      (∀ x : Rim n R, H.boundaryAt x h = u x) →
      ∀ x : Rim n R, L.boundaryAt x (B h) = T R u x := by
  obtain ⟨D,hD⟩ := T_exists H L hr
  let V := L.trace ∘L D
  have he (v : H.Even) (x : Rim n R) : L.boundaryAt x (V v) = T R (rep H hr v) x :=
    (L.atRim_apply x (D v)).trans (hD v (mem_disk.mpr x.2.le))
  have hk : H.vanish ≤ V.toLinearMap.ker := by
    intro v hv
    change V v = 0
    have hh : H.trace v = 0 := (Submodule.Quotient.mk_eq_zero H.vanish).mpr hv
    apply L.boundary_ext
    intro x
    rw [← map_zero V,he,he]
    apply T_congr hr.pos (rep3 hr v).c2 (rep3 hr 0).c2 _ x.2
    intro z hz
    exact (trace_rep hr v ⟨z,hz⟩).symm.trans (by rw [hh,← map_zero H.trace]; exact trace_rep hr 0 _)
  refine ⟨H.vanish.liftQL V hk,?_⟩
  intro h u hu hh x
  obtain ⟨v,rfl⟩ := H.trace_onto h
  exact (he v x).trans (T_congr hr.pos (rep3 hr v).c2 hu
    (fun z hz => (trace_rep hr v ⟨z,hz⟩).symm.trans (hh _)) x.2)

theorem J_exists (N : HolderModel n R α 2 ℝ) (H : HolderModel n R α 3 ℝ)
    (G : HolderModel n R α 0 ℝ) (L : HolderModel n R α 1 ℝ)
    (hr : RangeCondition R α) : ∃ D : Input N H →L[ℝ] Output G L, IsJ D := by
  obtain ⟨D₁,h₁⟩ := S₁_exists N G hr
  obtain ⟨D₂,h₂⟩ := S₂_exists N L hr
  obtain ⟨D₃,h₃⟩ := T_trace H L hr
  let f := ContinuousLinearMap.fst ℝ N.Even H.Boundary
  let g := ContinuousLinearMap.snd ℝ N.Even H.Boundary
  refine ⟨(D₁ ∘L f).prod ((L.trace ∘L D₂ ∘L f).prod (D₃ ∘L g)),?_,?_,fun _ => h₃⟩
  · intro y h u hu he x hx
    exact (h₁ y hx).trans (congrArg Prod.fst (J_same hr.pos (rep2 hr y) hu
      (rep_even hr y) ((rep_eq hr y).symm.trans he) hx))
  intro y h u hu he x
  have hx := mem_disk.mpr x.2.le
  exact ((L.atRim_apply x (D₂ y)).trans (h₂ y hx)).trans
    (congrArg (fun z : ℝ × ℝ × ℝ => z.2.1)
      (J_same hr.pos (rep2 hr y) hu (rep_even hr y) ((rep_eq hr y).symm.trans he) hx))

set_option maxHeartbeats 650000 in
theorem P_exists (M : HolderModel n R α 4 ℝ) (G : HolderModel n R α 0 ℝ)
    (L : HolderModel n R α 1 ℝ) (hr : RangeCondition R α)
    (ha : Regular R α 1 A) (he : ∀ z ∈ disk n R, A (-z) = A z) (d t : ℝ) :
    ∃ D : M.Even →L[ℝ] Output G L, IsP A (fun x => d • x) t D := by
  obtain ⟨D₁,h₁⟩ := P₁_exists M G hr ha he t
  obtain ⟨D₂,h₂⟩ := P₂_exists M L hr ha he
  obtain ⟨D₃,h₃⟩ := P₃_exists M L hr d t
  refine ⟨D₁.prod ((L.trace ∘L D₂).prod (L.trace ∘L D₃)),?_,?_⟩
  · intro s u hu h x hx
    exact (h₁ s hx).trans (congrArg Prod.fst (P_same hr.pos he (rep4 hr s) hu
      (rep_even hr s) ((rep_eq hr s).symm.trans h) hx d t))
  intro s u hu h x
  have hx := mem_disk.mpr x.2.le
  exact (Prod.ext ((L.atRim_apply x (D₂ s)).trans (h₂ s hx))
    ((L.atRim_apply x (D₃ s)).trans (h₃ s hx))).trans (congrArg Prod.snd
      (P_same hr.pos he (rep4 hr s) hu (rep_even hr s) ((rep_eq hr s).symm.trans h) hx d t))

end LLN

end CapillaryLp.DiskSpace
