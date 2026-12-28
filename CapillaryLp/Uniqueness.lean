import CapillaryLp.Area
import CapillaryLp.Young

/-! # Uniqueness for 1 < p < k + 1

We compare the mixed areas of two solutions. Equality in the integrated strict
tangent inequality identifies their supports, including on the boundary.
-/
noncomputable section

open Set Metric Filter Topology
open scoped RealInnerProductSpace ContDiff

namespace CapillaryLp

variable {n : ℕ} {R : ℝ} {u v : E n → ℝ} {x y : E n}

open MeasureTheory

variable {a : ℝ} {k : ℕ}

theorem scalar_comparison {U V X : ℝ} (ha : 0 < a) (hk : a < k)
    (hu : 0 < U) (hv : 0 < V) (hx : 0 < X)
    (haf : U^k * V ≤ X^(k+1))
    (hy : ∀ t : ℝ, 0 < t → (a+1)*t*X ≤ a*U + t^(a+1)*V) : U ≤ V := by
  by_contra! h
  let t := (U / V) ^ (a+1)⁻¹
  have ht : 1 < t := Real.one_lt_rpow ((one_lt_div hv).mpr h) (by positivity)
  have ht' : 0 < t := zero_lt_one.trans ht
  have htV : t ^ (a+1) * V = U := by
    unfold t
    rw [Real.rpow_inv_rpow (by positivity) (by positivity),div_mul_cancel₀ _ hv.ne']
  have he := hy t ht'
  rw [htV] at he
  have hle : t * X ≤ U := by
    apply le_of_mul_le_mul_left _ (show 0 < a+1 by positivity)
    linarith
  have hpow : t^(a+1) < t^(k+1) := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_lt_rpow_of_exponent_lt ht (by push_cast; linarith)
  have hc : U^(k+1) < (t*X)^(k+1) := calc
    _ = t^(a+1) * (U^k * V) := by rw [pow_succ]; nth_rw 2 [← htV]; ring
    _ < t^(k+1) * (U^k * V) := mul_lt_mul_of_pos_right hpow (by positivity)
    _ ≤ _ := by rw [mul_pow]; exact mul_le_mul_of_nonneg_left haf (by positivity)
  exact hc.not_ge (pow_le_pow_left₀ (by positivity) hle _)

theorem pairing_young (hR : 0 < R) (hu : Cap R u) (hv : Cap R v)
    (hpu : Positive R u) (hpv : Positive R v) (ha : 0 < a)
    (he : ∀ x ∈ disk n R, area k u x / u x ^ a = area k v x / v x ^ a)
    {t : ℝ} (ht : 0 < t) :
    (a+1)*t * pairing R k v u ≤ a * pairing R k u u + t^(a+1) * pairing R k v v ∧
    ((a+1)*t * pairing R k v u = a * pairing R k u u + t^(a+1) * pairing R k v v →
      EqOn u (t • v) (disk n R)) := by
  let f (x : E n) := (a+1)*t * (v x * area k u x)
  let g (x : E n) := a * (u x * area k u x) + t^(a+1) * (v x * area k v x)
  have hc : ContinuousOn (fun x => u x * area k u x) (disk n R) := hu.reg.cont.mul (area_cont hu.reg k)
  have hd : ContinuousOn (fun x => v x * area k v x) (disk n R) := hv.reg.cont.mul (area_cont hv.reg k)
  have hf : ContinuousOn f (disk n R) :=
    continuousOn_const.mul (hv.reg.cont.mul (area_cont hu.reg k))
  have hg : ContinuousOn g (disk n R) := (continuousOn_const.mul hc).add (continuousOn_const.mul hd)
  have hfi : (∫ x in disk n R, f x) = (a+1)*t * pairing R k v u :=
    integral_const_mul _ _
  have hgi : (∫ x in disk n R, g x) = a * pairing R k u u + t^(a+1) * pairing R k v v := by
    unfold g
    rw [integral_add ((hc.integrableOn_compact (disk_compact n R)).const_mul a)
      ((hd.integrableOn_compact (disk_compact n R)).const_mul (t^(a+1))),
      integral_const_mul,integral_const_mul]
    rfl
  have h (x : E n) (hx : x ∈ disk n R) := young_scaled ha ht (hpu _ hx) (hpv _ hx)
    (area_pos hu k hx) (he _ hx)
  have hle : ∀ x ∈ disk n R, f x ≤ g x := fun x hx => (h x hx).1
  rw [← hfi,← hgi]
  exact ⟨setIntegral_mono_on (hf.integrableOn_compact (disk_compact n R))
    (hg.integrableOn_compact (disk_compact n R)) (disk_compact n R).measurableSet hle,
    fun he _ hx => (h _ hx).2 (eqOn_of_integral_le hR hf hg hle he.ge hx)⟩

theorem pairing_compare (hn : 0 < n) (hR : 0 < R) (hu : Cap R u) (hv : Cap R v)
    (hpu : Positive R u) (hpv : Positive R v) (ha : 0 < a) (hak : a < k) (hk : k ≤ n)
    (he : ∀ x ∈ disk n R, area k u x / u x ^ a = area k v x / v x ^ a) :
    pairing R k u u ≤ pairing R k v v :=
  scalar_comparison ha hak (pairing_pos hn hR hu hu hpu hpu hk)
    (pairing_pos hn hR hv hv hpv hpv hk) (pairing_pos hn hR hu hv hpu hpv hk)
    (pairing_af hn hR hu hv hpu hpv hk)
    (fun _ ht => (pairing_young hR hu hv hpu hpv ha he ht).1)

theorem unique_area (hn : 0 < n) (hR : 0 < R) (hu : Cap R u) (hv : Cap R v)
    (hpu : Positive R u) (hpv : Positive R v) (ha : 0 < a) (hak : a < k) (hk : k ≤ n)
    (he : ∀ x ∈ disk n R, area k u x / u x ^ a = area k v x / v x ^ a) :
    EqOn u v (disk n R) := by
  have heq := (pairing_compare hn hR hu hv hpu hpv ha hak hk he).antisymm
    (pairing_compare hn hR hv hu hpv hpu ha hak hk (fun x hx => (he x hx).symm))
  have haf := pairing_af hn hR hu hv hpu hpv hk
  rw [← heq,← pow_succ] at haf
  have hle : pairing R k u u ≤ pairing R k v u :=
    le_of_pow_le_pow_left₀ (Nat.succ_ne_zero _) (pairing_pos hn hR hu hv hpu hpv hk).le haf
  obtain ⟨h,hh⟩ := pairing_young hR hu hv hpu hpv ha he zero_lt_one
  rw [← heq,Real.one_rpow,one_mul,mul_one] at h hh
  rw [one_smul] at hh
  exact hh (h.antisymm (by nlinarith))


end CapillaryLp

