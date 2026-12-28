import CapillaryLp.LLNKernelProduct

/-! # The equation and the normal derivative of the contracted Hessian -/

noncomputable section

open Set Metric Filter Topology
open scoped NNReal RealInnerProductSpace ContDiff Matrix.Norms.Elementwise

namespace CapillaryLp.DiskSpace.LLN

variable {n : ℕ} {R N : ℝ} {u v y h : E n → ℝ} {x a : E n}
    {A : E n → DualMat n} {β : E n → E n}

namespace Kernel

variable {α : ℝ≥0}

variable {U : ℕ → E n → ℝ} {s : ℕ → ℝ}

private theorem regular_jets {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [FiniteDimensional ℝ X] {A : ℕ → E n → X} (hr : RangeCondition R α)
    (hA : UniformRegular R α 2 A) (ha : ∀ i, ContDiff ℝ 2 (A i)) :
    UniformRegular R α 1 (fun i x => fderiv ℝ (A i) x (outward R x)) ∧
    (∀ a, UniformRegular R α 1 (fun i x => fderiv ℝ (A i) x a)) ∧
    ∀ a, UniformRegular R α 0 (fun i x => D2V (A i) x a a) := by
  have hd := hA.diff hr.pos (fun i _ _ => cd2_diff (ha i).contDiffAt)
  have hdd := hd.diff hr.pos (fun i _ _ => cd2_diffD (ha i).contDiffAt)
  exact ⟨hd.ap (uniform_outward hr 1),hd.eval,fun a => (hdd.eval a).eval a⟩

set_option maxHeartbeats 650000 in
theorem interior_equations {A : ℕ → E n → DualMat n} (hn : 2 ≤ n) (hr : RangeCondition R α)
    (hA : UniformRegular R α 2 A) (ha : ∀ i, ContDiff ℝ 2 (A i))
    (hu : ∀ i, C4 R (U i)) (hU : UniformRegular R α 3 U)
    (hi : ∀ i x, x ∈ disk n R → P₁ (A i) (s i^2) (U i) x = 0)
    (hb : ∀ i x, ‖x‖ = R → P₂ R (A i) (U i) x = 0) :
    let Y := principalTrace A U
    (∀ i, C2 R (Y i)) ∧ UniformRegular R α 1 Y ∧
    UniformRegular R α 0 (fun i x => lap (Y i) x - s i^2 * Y i x) ∧
    ∃ G : ℕ → E n → ℝ, UniformRegular R α 1 G ∧
      (∀ i x, ‖x‖ = R → fderiv ℝ (Y i) x (outward R x) = G i x) ∧
      ∀ b : ℕ → ℝ, UniformRegular R α 2 (fun i => b i • U i) →
        UniformRegular R α 0 (fun i => b i • G i) := by
  have _ : 0 < n := by omega
  have hc : UniformRegular R α 1 (fun i => Hess (U i)) :=
    (uniform_D2 hr (fun i => (hu i).c3.c2) hU).linear (matOf n)
  obtain ⟨hn',hd,hdd⟩ := @regular_jets n R α (DualMat n) _ _
    (inferInstanceAs (FiniteDimensional ℝ (DualMat n))) A hr hA ha
  have ht := uniform_D3 hr (fun i => (hu i).c3) hU
  let G (i : ℕ) (x : E n) := fderiv ℝ (A i) x (outward R x) (Hess (U i) x)
  refine ⟨fun i x hx => (ha i).contDiffAt.clm_apply (cd4_Hess (hu i _ hx)),hA.down.ap hc,
    ?_,G,hn'.ap hc,fun i x hx => trace_boundary (ha i).contDiffAt
      (hu i _ (mem_disk.mpr hx.le)) (hb i x hx),?_⟩
  · have hh (j : Fin n) : UniformRegular R α 0 (fun i x =>
        fderiv ℝ (A i) x (e j) (matOf n (D3 (U i) x (e j))) +
          (fderiv ℝ (A i) x (e j) (matOf n (D3 (U i) x (e j))) +
            D2V (A i) x (e j) (e j) (Hess (U i) x))) := by
      have h := (hd (e j)).down.ap ((ht.eval (e j)).linear (matOf n))
      exact h.add (h.add ((hdd (e j)).ap hc.down))
    exact (UniformRegular.sum hr Finset.univ hh).congr fun i x hx =>
      (trace_lap (ha i).contDiffAt (hu i x hx) _ (hi i x hx)).symm
  · intro b h
    have hu' (i : ℕ) : C2 R (b i • U i) :=
      fun z hz => contDiffAt_const.smul ((hu i).c3.c2 _ hz)
    have hh := (uniform_D2 hr hu' h).linear (matOf n)
    refine (hn'.down.ap hh).congr ?_
    intro i x hx
    change fderiv ℝ (A i) x (outward R x) (Hess (b i • U i) x) = _
    rw [Hess_smul ((hu i).c3.c2 _ hx),map_smul]
    rfl

end Kernel

end CapillaryLp.DiskSpace.LLN
