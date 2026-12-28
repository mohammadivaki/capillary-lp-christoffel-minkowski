import CapillaryLp.LocalDerivative
import TauCeti.Analysis.Holder.C2HolderBoundary.Ball
import TauCeti.Analysis.PDE.Regularity.Hessian.Schauder.Solvability
import TauCeti.Analysis.Sobolev.LipschitzDomain.GraphPatch

/-! # Invertibility for the zero Dirichlet problem -/
noncomputable section

open Set Metric Filter Topology TauCeti
open scoped NNReal RealInnerProductSpace ContDiff

namespace CapillaryLp.DiskSpace.Interior

variable {n : ℕ} {R r : ℝ} {α β : ℝ≥0} {x y : E n}

open Matrix
open scoped Matrix.Norms.Elementwise

variable {k : ℕ} {a : ℝ} {u f g : E n → ℝ} {v : Solution n R α} {z : LocalH n r β (Record n)}

open CkHolderSpaceOn

theorem to_local {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y] {F : E n → Y}
    (hα : 0 < α) (hb : β ≤ α) (hr : r ≤ R) (hf : Holds α F (disk n R)) :
    ∃ B : LocalH n r β Y, ∀ p : subball n r, B p = F p := by
  obtain ⟨K,hK⟩ := hf
  let z := pack α (hK.continuousOn hα) hK
  let g (p : subball n r) : disk n R := ⟨p.val,mem_large hr p⟩
  have hl : LipschitzWith 1 g := LipschitzWith.of_dist_le_mul fun p q => by
    simp [g,Subtype.dist_eq]
  exact ⟨HolderSpace.inclusionL hb (HolderSpace.compLipschitzL _ hl z),fun _ => rfl⟩

def entry (i j : Fin n) : DualMat n →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap {
    toFun := fun L => L (Matrix.single i j 1)
    map_add' := by intros; rfl
    map_smul' := by intros; rfl }

attribute [local instance high] InnerProductSpace.toNormedSpace

set_option maxHeartbeats 600000 in
theorem EllipticOn.inv {A : E n → DualMat n} {c : E n → ℝ} {D : LocalLin n r β}
    (h : EllipticOn R α A c) (hn : 0 < n) (hr : r ≤ R)
    (hβ : 0 < β) (hb : β < α) (ha : α ≤ 1)
    (he : ∀ q : ZeroData n r β, ∀ p : subball n r,
      D q p = A p (Hess q.val.extend p) - c p * q.val.extend p) :
    D.IsInvertible := by
  cases n with
  | zero => omega
  | succ n =>
    have hα := hβ.trans hb
    let Ω := subball (n+1) r
    have hc : (Ω : Set (E (n+1))).HasC2HolderBoundary β :=
      hasC2HolderBoundary_ball _ _ (hb.le.trans ha)
    have hl := hc.hasLipschitzGraphBoundary.isLipschitzDomain (n:=n) (by simp [E])
    have hd : Bornology.IsBounded (Ω : Set (E (n+1))) := isBounded_ball
    obtain ⟨l,_,hl',_,hu⟩ := compact_elliptic
      ((disk_compact _ _).image_of_continuousOn (h.holder.cont hα))
      (by rintro _ ⟨x,hx,rfl⟩; exact h.pos x hx)
    have hex (i j : Fin (n+1)) :
        ∃ B : LocalH (n+1) r β ℝ, ∀ p : Ω, B p = principal _ (A p) i j :=
      to_local hα hb.le hr (h.holder.clm (entry i j))
    choose B hB using hex
    obtain ⟨C,hC⟩ := to_local hα hb.le hr h.lower
    have h₁ (p : Ω) (ξ : E (n+1)) :
        l * ‖ξ‖^2 ≤ (Matrix.of fun i j => B i j p).toQuadraticForm' ξ := by
      have hh : (Matrix.of fun i j => B i j p) = principal _ (A p) := by
        ext i j
        exact hB i j p
      rw [hh,toQuadraticForm'_apply]
      exact (hu _ (mem_image_of_mem _ (mem_large hr p))).1 ξ
    have h₂ (p : Ω) : (-C) p ≤ 0 := by
      simpa only [HolderSpace.neg_apply,hC,neg_nonpos] using h.nonneg _ (mem_large hr p)
    have hi := isInvertible_nonDivergenceOperatorL_comp_subtypeL (Ω:=Ω) hl hd (hb.trans_le ha)
      hβ hc (a:=B) (b:=0) (c:=-C) hl' h₁ h₂
    have hD : D = nonDivergenceOperatorL hl hd (hb.le.trans ha) B 0 (-C) ∘L
        (vanishingOnFrontierSubmodule 2 β Ω ℝ).subtypeL := by
      ext q p
      rw [he,ContinuousLinearMap.comp_apply,Submodule.subtypeL_apply,
        nonDivergenceOperatorL_apply hl hd _ q.val q.val.extend_apply,← contract]
      simp only [hB,HolderSpace.neg_apply,hC,Pi.zero_apply,HolderSpace.zero_apply,zero_mul,
        Finset.sum_const_zero,add_zero,neg_mul,sub_eq_add_neg]
      rfl
    rwa [hD]

end CapillaryLp.DiskSpace.Interior

