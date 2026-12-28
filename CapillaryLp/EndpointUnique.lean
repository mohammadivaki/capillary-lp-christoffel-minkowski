import CapillaryLp.MixedTangent

/-! # Uniqueness for the even Christoffel–Minkowski problem at q = 1 -/
noncomputable section

open Set Metric Filter Topology
open scoped RealInnerProductSpace ContDiff

namespace CapillaryLp

variable {n : ℕ} {R : ℝ} {u v : E n → ℝ} {x y : E n}

open MeasureTheory ConvexBody Matrix

variable {k : ℕ} {φ W : E n → ℝ} {a p θ : ℝ} {A B C : Mat n}

theorem variation_eq (hR : 0 < R) (hk : 1 ≤ k) (hkn : k ≤ n)
    (hu : Cap R u) (hv : Cap R v) (hw : Cap R W) (hp : Positive R u) (hq : Positive R v)
    (he : EqOn (mixedHess k u W) (mixedHess k v W) (disk n R)) :
    EqOn (mixedHess k u W) (mixedVariation k u W v) (disk n R) := by
  have hh : integralPair R u (mixedVariation k u W v) ≤ integralPair R u (mixedHess k u W) := by
    rw [(DiskSpace.signed_pair hR hk hkn hu hp hw hv.reg hv.robin).1]
    refine le_trans (le_of_eq ?_) (variation_integral_le hR hk hkn hv hu hw hq he.symm)
    exact setIntegral_congr_fun (disk_compact n R).measurableSet
      fun _ hx => congrArg (_ * ·) (he hx)
  have heq := eqOn_of_integral_le
    (u:=fun x => u x * mixedHess k u W x) (v:=fun x => u x * mixedVariation k u W v x)
    hR (hu.reg.cont.mul (mixedHess_cont hu.reg hw.reg k))
    (hu.reg.cont.mul (DiskSpace.variation_cont (by omega) k hu.reg hw.reg hv.reg))
    (fun _ hx => mul_le_mul_of_nonneg_left (variation_tangent hk hkn hu hv hw he hx) (hp _ hx).le) hh
  exact fun _ hx => mul_left_cancel₀ (hp _ hx).ne' (heq hx)

theorem mixed_unique (hR : 0 < R) (hn : 2 ≤ n) (hk : 1 ≤ k) (hkn : k ≤ n)
    (hu : Cap R u) (hv : Cap R v) (hw : Cap R W) (hp : Positive R u) (hq : Positive R v)
    (hw' : Positive R W) (hu' : EvenOn R u) (hv' : EvenOn R v)
    (he : EqOn (mixedHess k u W) (mixedHess k v W) (disk n R)) :
    EqOn u v (disk n R) := by
  have hc : C2 R (u-v) := fun _ hx => (hu.reg _ hx).sub (hv.reg _ hx)
  have hs : EvenOn R (u-v) := by
    intro x hx
    simp only [Pi.sub_apply,hu' _ hx,hv' _ hx]
  have hl := variation_eq hR hk hkn hu hv hw hp hq he
  have hz : EqOn (u-v) 0 (disk n R) := by
    apply linear_kernel_zero hR hn hk hu hw hp hw' hc (hu.robin_sub hv) hs
    intro x hx
    rw [mixedVariation,Hess_sub (hu.reg x hx) (hv.reg x hx),map_sub,slot_left hk hkn]
    exact sub_eq_zero.mpr (hl hx)
  exact fun _ hx => sub_eq_zero.mp (hz hx)

theorem Solves.unique_one (h : Solves R k 1 φ u) (h' : Solves R k 1 φ v)
    (hR : 0 < R) (hk : 1 ≤ k) (hkn : k < n) (hu : EvenOn R u) (hv : EvenOn R v) :
    EqOn u v (disk n R) := by
  apply mixed_unique hR (by omega) hk hkn.le h.cap h'.cap (model_cap n R)
    h.pos h'.pos (model_positive n hR) hu hv
  intro x hx
  have he := (h.density hkn.le hx).trans (h'.density hkn.le hx).symm
  simpa only [area,mixedHess,Hess_model,sub_self,Real.rpow_zero,div_one] using he

theorem Solves.unique_even (h : Solves R k p φ u) (h' : Solves R k p φ v)
    (hR : 0 < R) (hk : 1 ≤ k) (hkn : k < n) (hp : 1 ≤ p) (hpk : p < k+1)
    (hu : EvenOn R u) (hv : EvenOn R v) : EqOn u v (disk n R) := by
  rcases hp.eq_or_lt with rfl|hp
  · exact h.unique_one h' hR hk hkn hu hv
  exact h.unique h' (by omega) hR hkn.le hp hpk

end CapillaryLp

