import CapillaryLp.FrechetInterior

/-! # The interior and boundary operators as a single nonlinear map -/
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

variable {M : HolderModel n R α (m+2) ℝ} {N : HolderModel n R α m ℝ}
    {J : HolderModel n R α (m+1) ℝ} {k : ℕ} {F G : X → E n → ℝ}

variable {S : M.Even → N.Even} {z z₀ : M.Even} {φ : E n → ℝ}

def SystemOne (M : HolderModel n R α (m+2) ℝ) (N : HolderModel n R α m ℝ)
    (J : HolderModel n R α (m+1) ℝ) (k : ℕ) (φ : E n → ℝ)
    (P : M.Even → N.Even × J.Boundary) : Prop :=
  ∀ z v, C2 R v → EqOn (M.function z) v (disk n R) →
    EqOn (N.function (P z).1) (fun x => sigma k (CapillaryLp.lift v) x - φ x) (disk n R) ∧
    ∀ x : Rim n R, J.boundaryAt x (P z).2 = fderiv ℝ v x (mu R x) - R⁻¹ * v x

/-- At the spherical support s, the Fréchet derivative is a bounded linear
isomorphism onto the full space of even interior and boundary data. -/
def FrechetIso (M : HolderModel n R α (m+2) ℝ) (N : HolderModel n R α m ℝ)
    (J : HolderModel n R α (m+1) ℝ) (k : ℕ) (φ s : E n → ℝ) : Prop :=
  ∃ (z : M.Even) (P : M.Even → N.Even × J.Boundary)
    (L : M.Even ≃L[ℝ] N.Even × J.Boundary),
    EqOn (M.function z) s (disk n R) ∧ SystemOne M N J k φ P ∧ ContDiff ℝ ∞ P ∧
    P z = 0 ∧ HasFDerivAt P L.toContinuousLinearMap z

theorem Background.support_class (h : Background R k u) (M : HolderModel n R α m ℝ)
    (hr : RangeCondition R α) : ∃ z, EqOn (M.function z) (support u) (disk n R) := by
  have hc : Smooth R (support u) :=
    fun x hx => (h.smooth _ hx).div w_smooth.contDiffAt (w_pos x).ne'
  exact M.of_even hr.low (regular_smooth hr.high.le hc m) fun x hx => by
    rw [support,support,h.even x hx,w_neg]

theorem Background.frechet_full (h : Background R k u)
    (M : HolderModel n R α (m+2) ℝ) (N : HolderModel n R α m ℝ)
    (J : HolderModel n R α (m+1) ℝ) (hr : RangeCondition R α)
    (hφ : EqOn (sigma k u) φ (disk n R))
    (hh : InverseData R α m (sigmaOperator k u) (conormalFactor R)) :
    FrechetIso M N J k φ (support u) := by
  obtain ⟨L,hL⟩ := hh.spherical M N J hr
  obtain ⟨S,hS,hS'⟩ := holder_sigma M N hr k
  have hs : EvaluatesSigma M N k S := hS'
  obtain ⟨z,hz⟩ := h.support_class M hr
  let B := ContinuousLinearMap.snd ℝ N.Even J.Boundary ∘L L.toContinuousLinearMap
  let P (v : M.Even) := (S v - S z,B v)
  have hc : C2 R (support u) := fun _ hx => support_cd2 (h.cap.reg _ hx)
  have he : EqOn (N.function (S z)) φ (disk n R) := by
    have hu := hS' _ _ hc hz
    rw [lift_support] at hu
    exact hu.trans hφ
  have hb (v : M.Even) (f : E n → ℝ) (hf : C2 R f) (hv : EqOn (M.function v) f (disk n R))
      (x : Rim n R) : J.boundaryAt x (B v) = fderiv ℝ f x (mu R x) - R⁻¹ * f x :=
    ((hL v f hf hv).2 x).symm.trans (boundary_spherical hr.pos (hf.diff (mem_disk.mpr x.2.le)))
  refine ⟨z,P,L,hz,?_,(hS.sub contDiff_const).prodMk B.contDiff,?_,?_⟩
  · intro v f hf hv
    refine ⟨fun x hx => ?_,hb _ _ hf hv⟩
    change N.function (S v - S z) x = _
    rw [← N.atPoint_apply ⟨x,hx⟩,map_sub,N.atPoint_apply,N.atPoint_apply,
      hS' _ _ hf hv hx,he hx]
  · refine Prod.ext (sub_self _) (J.boundary_ext fun x => ?_)
    change J.boundaryAt x (B z) = J.boundaryAt x 0
    rw [hb z _ hc hz,support_robin hr.pos h.cap x.2,sub_self,map_zero]
  · have hd : HasFDerivAt P ((fderiv ℝ S z).prod B) z :=
      ((hS.differentiable (by simp) z).hasFDerivAt.sub_const (S z)).prodMk B.hasFDerivAt
    have heq : (fderiv ℝ S z).prod B = L.toContinuousLinearMap := by
      apply ContinuousLinearMap.ext
      intro v
      obtain ⟨f,hf,_,_,hv⟩ := M.representative hr (by omega) v
      exact Prod.ext (N.ext_even hr.pos
        ((hs.deriv_at_support hS h.high.le h.cap.reg hf hz hv).trans (hL v f hf hv).1)) rfl
    rwa [heq] at hd

theorem Background.frechet (h : Background R k u)
    (M : HolderModel n R α (m+2) ℝ) (N : HolderModel n R α m ℝ)
    (J : HolderModel n R α (m+1) ℝ) (hr : RangeCondition R α)
    (hφ : EqOn (sigma k u) φ (disk n R)) (hi : HomogeneousIso R α m (sigmaOperator k u)) :
    FrechetIso M N J k φ (support u) :=
  h.frechet_full M N J hr hφ (hi.full hr (sigmaOperator_data hr.pos h.smooth h.even k))

end CapillaryLp.DiskSpace

