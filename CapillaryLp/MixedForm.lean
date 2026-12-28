import CapillaryLp.Area

/-! # The mixed Hessian integral with distinct arguments -/
noncomputable section

open Set Metric Filter Topology
open scoped RealInnerProductSpace ContDiff

namespace CapillaryLp

variable {n : ℕ} {R : ℝ} {u v : E n → ℝ} {x y : E n}

open MeasureTheory ConvexBody Matrix Function

abbrev Caps (n : ℕ) (R : ℝ) := {u : E n → ℝ // Cap R u}

variable {g : E n → ℝ} {k : ℕ}

def capSum (u v : Caps n R) (t : ℝ) (ht : 0 < t) : Caps n R :=
  ⟨u.val + t • v.val,u.property.add (v.property.smul ht)⟩

def mixedDensity (X : Fin n → Caps n R) (x : E n) :=
  mixedDiscriminant (fun i => Hess (X i).val x)

def mixedIntegral (g : E n → ℝ) (X : Fin n → Caps n R) :=
  ∫ x in disk n R, g x * mixedDensity X x

def mixedSolid (g : E n → ℝ) (X : Fin n → Caps n R) :=
  ((n:ℝ)+1) * firstMV (solid R g) (fun i => solid R (X i).val)

theorem mixedDensity_cont (X : Fin n → Caps n R) :
    ContinuousOn (mixedDensity X) (disk n R) :=
  mixed_cont (A := fun x i => Hess (X i).val x) (fun i => (X i).property.reg.Hess_cont)

theorem mixedDensity_sum (hx : x ∈ disk n R) (a b : Caps n R) (t : ℝ) (ht : 0 < t)
    (X : Fin n → Caps n R) (i : Fin n) :
    mixedDensity (update X i (capSum b a t ht)) x =
      mixedDensity (update X i b) x + t * mixedDensity (update X i a) x := by
  let H (u : Caps n R) := Hess u.val x
  have he (v : Caps n R) :
      mixedDensity (update X i v) x = mixedDiscriminant (update (H ∘ X) i (H v)) := by
    refine congrArg mixedDiscriminant (funext fun j => ?_)
    by_cases hj : j = i <;> simp [hj,H]
  have hl : H (capSum b a t ht) = H b + t • H a := by
    unfold H capSum
    rw [Hess_add (b.property.reg _ hx) ((a.property.smul ht).reg _ hx),Hess_smul (a.property.reg _ hx)]
  rw [he,he,he,hl,mixedDiscriminant_update_add,mixedDiscriminant_update_smul]

theorem mixedIntegral_sum (hg : C2 R g) (a b : Caps n R) (t : ℝ) (ht : 0 < t)
    (X : Fin n → Caps n R) (i : Fin n) :
    mixedIntegral g (update X i (capSum b a t ht)) =
      mixedIntegral g (update X i b) + t * mixedIntegral g (update X i a) := by
  have hi (v : Caps n R) : IntegrableOn (fun x => g x * mixedDensity (update X i v) x)
      (disk n R) volume := (hg.cont.mul (mixedDensity_cont (update X i v))).integrableOn_compact
    (disk_compact n R)
  rw [mixedIntegral,mixedIntegral,mixedIntegral,← integral_const_mul,← integral_add (hi b)
    ((hi a).const_mul t)]
  refine setIntegral_congr_fun (disk_compact n R).measurableSet fun x hx => ?_
  rw [mixedDensity_sum hx]
  ring

theorem mixedSolid_sum (hn : 0 < n) (hR : 0 < R) (a b : Caps n R) (t : ℝ) (ht : 0 < t)
    (X : Fin n → Caps n R) (i : Fin n) :
    mixedSolid g (update X i (capSum b a t ht)) =
      mixedSolid g (update X i b) + t * mixedSolid g (update X i a) := by
  let H (u : Caps n R) := solid R u.val
  have he (v : Caps n R) :
      (fun j => solid R (update X i v j).val) = update (H ∘ X) i (H v) := by
    funext j
    by_cases hj : j = i <;> simp [hj,H]
  have hl : H (capSum b a t ht) = H b + t • H a := by
    unfold H capSum
    rw [solid_add hn hR b.property (a.property.smul ht),solid_smul hn hR a.property ht]
  unfold mixedSolid firstMV
  rw [he,he,he,hl,Fin.cons_update,mixedVolume_update_add,mixedVolume_update_smul _ _ ht.le,
    Fin.cons_update,Fin.cons_update]
  ring


end CapillaryLp

