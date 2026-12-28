import CapillaryLp.MixedIdentity
import CapillaryLp.Maclaurin
import CapillaryLp.Young

/-! # Equality for the mixed Hessians in the kernel of the unshifted operator -/
noncomputable section

open Set Metric Filter Topology
open scoped RealInnerProductSpace ContDiff

namespace CapillaryLp

variable {n : ℕ} {R : ℝ} {u v : E n → ℝ} {x y : E n}

open MeasureTheory ConvexBody Matrix Function

variable {g : E n → ℝ} {k : ℕ}

theorem mixedDensity_pos (X : Fin n → Caps n R) (hx : x ∈ disk n R) :
    0 < mixedDensity X x :=
  mixedDiscriminant_pos_of_posDef (fun i => (X i).property.Hess_posDef hx)

theorem double_cons_md (f g : Caps (n+2) R) (X : Fin n → Caps (n+2) R) (x : E (n+2)) :
    mixedDensity (Fin.cons f (Fin.cons g X)) x =
      mixedDiscriminant (mdTuple (Hess f.val x) (Hess g.val x) (fun i => Hess (X i).val x)) := by
  let L (a : Caps (n+2) R) := Hess a.val x
  rw [mixedDensity,cons_map L,cons_map L]
  let Z := (Fin.cons (L f) (Fin.cons (L g) (fun i => L (X i))) : Fin (n+2) → Mat (n+2))
  have he := (mv_cons_update (L f) (L g) (L f) (L g) (fun i => L (X i))).symm.trans
    (md_update (by omega) _ _ Z)
  rw [he]
  refine congrArg mixedDiscriminant (congrArg (mdTuple (L f) (L g)) (funext fun i => ?_))
  change (Fin.cons (L f) (Fin.cons (L g) (fun i => L (X i))) :
    Fin (n+2) → Mat (n+2)) i.succ.succ = L (X i)
  simp

theorem mixed_equality_local (f g : Caps (n+2) R) (X : Fin n → Caps (n+2) R)
    {x : E (n+2)} (hx : x ∈ disk (n+2) R)
    (he : mixedDensity (Fin.cons f (Fin.cons g X)) x = mixedDensity (Fin.cons g (Fin.cons g X)) x) :
    mixedDensity (Fin.cons f (Fin.cons f X)) x ≤ mixedDensity (Fin.cons g (Fin.cons g X)) x ∧
    (mixedDensity (Fin.cons f (Fin.cons f X)) x = mixedDensity (Fin.cons g (Fin.cons g X)) x →
      Hess f.val x = Hess g.val x) := by
  let P (i : Fin n) := Hess (X i).val x
  have hf := (f.property.Hess_posDef hx).isHermitian.isSymm
  have hg := g.property.Hess_posDef hx
  have hp (i : Fin n) : (P i).PosDef := (X i).property.Hess_posDef hx
  have hd := mixedDensity_pos (Fin.cons g (Fin.cons g X)) hx
  simp only [double_cons_md] at hd he ⊢
  have hh := mixedDiscriminant_mdTuple_mul_le_sq_of_posSemidef (show 2 ≤ n+2 by omega) hf
    hg.posSemidef (P := fun i => Hess (X i).val x) (fun i => (hp i).posSemidef)
  rw [he,sq] at hh
  refine ⟨le_of_mul_le_mul_right hh hd,fun hh' => ?_⟩
  have hl := mixedDiscriminant_mdTuple_mul_eq_sq_iff (show 2 ≤ n+2 by omega) hf hg (P := fun i => Hess (X i).val x) hp
  obtain ⟨c,hc⟩ := hl.mp (by rw [hh',he,sq])
  rw [hc,mixedDiscriminant_mdTuple_smul_left (by omega)] at he
  have h1 := mul_right_cancel₀ hd.ne' (he.trans (one_mul _).symm)
  rw [hc,h1,one_smul]

theorem mixed_equality (hR : 0 < R) (f g : Caps (n+2) R)
    (hf : Positive R f.val) (hg : Positive R g.val) (X : Fin n → Caps (n+2) R)
    (he : EqOn (mixedDensity (Fin.cons f (Fin.cons g X))) (mixedDensity (Fin.cons g (Fin.cons g X)))
      (disk (n+2) R)) : EqOn (Hess f.val) (Hess g.val) (disk (n+2) R) := by
  have hs : EqOn (mixedDensity (Fin.cons g (Fin.cons f X))) (mixedDensity (Fin.cons g (Fin.cons g X)))
      (disk (n+2) R) := by
    intro x hx
    refine Eq.trans ?_ (he hx)
    rw [double_cons_md,double_cons_md,mixedDiscriminant_mdTuple_swap (by omega)]
  have he' (a : Caps (n+2) R) :
      mixedIntegral a.val (Fin.cons f (Fin.cons g X)) =
        mixedIntegral a.val (Fin.cons g (Fin.cons g X)) :=
    setIntegral_congr_fun (disk_compact _ _).measurableSet fun _ hx => congrArg (_ * ·) (he hx)
  have heq : mixedIntegral g.val (Fin.cons f (Fin.cons f X)) =
      mixedIntegral g.val (Fin.cons g (Fin.cons g X)) := by
    rw [mixed_swap hR g f hg hf]
    refine Eq.trans ?_ ((mixed_swap hR f g hf hg (Fin.cons g X)).trans (he' g))
    exact setIntegral_congr_fun (disk_compact _ _).measurableSet fun _ hx => congrArg (_ * ·) (hs hx)
  have hc {x : E (n+2)} (hx : x ∈ disk (n+2) R) := mixed_equality_local f g X hx (he hx)
  have hh := eqOn_of_integral_le (u := fun x => g.val x * mixedDensity (Fin.cons f (Fin.cons f X)) x)
    (v := fun x => g.val x * mixedDensity (Fin.cons g (Fin.cons g X)) x)
    hR (g.property.reg.cont.mul (mixedDensity_cont _)) (g.property.reg.cont.mul (mixedDensity_cont _))
    (fun x hx => mul_le_mul_of_nonneg_left (hc hx).1 (hg _ hx).le) heq.ge
  exact fun _ hx => (hc hx).2 (mul_left_cancel₀ (hg _ hx).ne' (hh hx))


end CapillaryLp

