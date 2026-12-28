import CapillaryLp.SignedPair
import CapillaryLp.Touch

/-! # The mixed discriminant at two matrices on the same level -/
noncomputable section

open Set Metric Filter Topology
open scoped RealInnerProductSpace ContDiff

namespace CapillaryLp

variable {n : ℕ} {R : ℝ} {u v : E n → ℝ} {x y : E n}

open MeasureTheory ConvexBody Matrix

variable {k : ℕ} {φ W : E n → ℝ} {a p θ : ℝ} {A B C : Mat n}

theorem md_tangent (hk : 1 ≤ k) (hkn : k ≤ n)
    (ha : A.PosDef) (hb : B.PosDef) (hc : C.PosDef) (he : md k A C = md k B C) :
    md k A C ≤ slot k A C B := by
  let f (i : Fin (k+1)) := mixedDiscriminant (triple n k i.val B A C)
  have hp (i : Fin (k+1)) : 0 < f i := by
    apply mixedDiscriminant_pos_of_posDef
    intro l
    unfold triple
    split
    · exact hb
    split <;> assumption
  have hh := pow_ge_mul_pow_of_log_concave hk hp (fun _ hj hj' =>
    md_triple hkn hj hj' hb.posSemidef ha.posSemidef hc.posSemidef) 1 hk
  have hn : 0 < n := by omega
  have ht : triple n k 1 B A C = Function.update (copies n k A C) ⟨0,hn⟩ B := by
    funext i
    by_cases h : i = ⟨0,hn⟩
    · simp [h,triple]
    have hn' : ¬ i.val < 1 := fun e => h (Fin.ext (by simp; omega))
    rw [Function.update_of_ne h,triple,ite_eq_right hn',copies]
  have hl : md k A C ^ (k-1) * md k B C ≤ slot k A C B ^ k := by
    simpa only [f,Fin.val_zero,triple_zero,triple_full,pow_one,ht,slot_apply hn,md] using hh
  rw [← he,← pow_succ,Nat.sub_add_cancel hk] at hl
  apply le_of_pow_le_pow_left₀ (by omega : k ≠ 0) _ hl
  have hh' := hp ⟨1,by omega⟩
  simpa only [f,ht,slot_apply hn] using hh'.le

theorem variation_tangent (hk : 1 ≤ k) (hkn : k ≤ n) (hu : Cap R u) (hv : Cap R v)
    (hw : Cap R W) (he : EqOn (mixedHess k u W) (mixedHess k v W) (disk n R))
    (hx : x ∈ disk n R) : mixedHess k u W x ≤ mixedVariation k u W v x :=
  md_tangent hk hkn (hu.Hess_posDef hx) (hv.Hess_posDef hx) (hw.Hess_posDef hx) (he hx)

theorem variation_integral_le (hR : 0 < R) (hk : 1 ≤ k) (hkn : k ≤ n)
    (hu : Cap R u) (hv : Cap R v) (hw : Cap R W) (hp : Positive R u)
    (he : EqOn (mixedHess k u W) (mixedHess k v W) (disk n R)) :
    integralPair R u (mixedHess k u W) ≤ integralPair R v (mixedHess k v W) := by
  have hh : integralPair R v (mixedHess k v W) = integralPair R u (mixedVariation k u W v) := by
    rw [(DiskSpace.signed_pair hR hk hkn hu hp hw hv.reg hv.robin).1]
    exact setIntegral_congr_fun (disk_compact n R).measurableSet
      fun _ hx => congrArg (_ * ·) (he hx).symm
  rw [hh]
  exact setIntegral_mono_on
    ((hu.reg.cont.mul (mixedHess_cont hu.reg hw.reg k)).integrableOn_compact (disk_compact _ _))
    ((hu.reg.cont.mul (DiskSpace.variation_cont (by omega) k hu.reg hw.reg hv.reg)).integrableOn_compact
      (disk_compact _ _)) (disk_compact n R).measurableSet
    fun _ hx => mul_le_mul_of_nonneg_left (variation_tangent hk hkn hu hv hw he hx) (hp _ hx).le

end CapillaryLp

