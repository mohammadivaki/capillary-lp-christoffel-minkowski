import CapillaryLp.Density
import CapillaryLp.InteriorUpper

/-! # The mixed discriminant inequality at an interior maximum -/
noncomputable section

open Set Metric Filter Topology
open scoped RealInnerProductSpace ContDiff

namespace CapillaryLp

variable {n : ℕ} {R : ℝ} {u v : E n → ℝ} {x y : E n}

open Matrix
open scoped Matrix.Norms.Elementwise

variable {A J c q : ℝ} {a z : E n} {k : ℕ} {φ : E n → ℝ}

theorem linearArea_lower (hu : Cap R u) (hx : x ∈ disk n R)
    (hk : 1 ≤ k) (hkn : k ≤ n) (hp : 0 < factor x z) (hz : recenter x z ∈ disk n R)
    {t : ℝ} (ht : t ^ k * area k u x ≤ area k u (recenter x z) / factor x z ^ (n + 2)) :
    area k u x * t ≤ linearArea k u x z := by
  have hh := hu.Hess_posDef hx
  have hw := Hess_w_pos x
  have hh' := pull_pos hp (hu.reg _ hz) (hu.pos _ hz)
  have hw' := pull_pos hp (w_cd2 _) (fun _ hb => D2_w_pos _ hb)
  have h1 := slot_power hk hkn hh hw hh'
  have h2 := md_mono_right hh'.posSemidef hw'.posSemidef (pull_w_order hp) k
  have h3 := area_pos hu k hx
  rw [← area_pull hp.ne' (hu.reg _ hz) hkn] at ht
  apply le_of_pow_le_pow_left₀ (by omega : k ≠ 0) (slot_nn hh.posSemidef hw.posSemidef hh'.posSemidef k)
  calc
    _ = area k u x ^ (k-1) * (t^k * area k u x) := by
      rw [mul_pow,mul_comm (t^k),← mul_assoc,← pow_succ,Nat.sub_add_cancel hk]
    _ ≤ _ := (mul_le_mul_of_nonneg_left (ht.trans h2) (pow_nonneg h3.le (k-1))).trans h1

theorem Solves.interior_compare (hu : Solves R k q φ u) (hx : ‖x‖ < R)
    (hk : 1 ≤ k) (hkn : k ≤ n) (hq : 1 ≤ q) (hφ : Positive R φ) :
    ∀ᶠ z in 𝓝 0, area k u x * testDensity k q φ x (u x) (gradient u x) z ≤
      linearArea k u x z := by
  have hm := mem_disk.mpr hx.le
  have hg : ContinuousAt (tangentValue x (u x) (gradient u x)) x := by
    unfold tangentValue
    fun_prop
  have h0 : ∀ᶠ z in 𝓝 0, 0 < tangentValue x (u x) (gradient u x) (recenter x z) := by
    have hre : Tendsto (recenter x) (𝓝 0) (𝓝 x) := by
      simpa using (recenter_cd0 (m := 1) x).continuousAt.tendsto
    exact (hg.tendsto.comp hre).eventually (lt_mem_nhds (by simpa using hu.pos x hm))
  filter_upwards [recenter_mem hx,factor_pos x,h0] with z hz hp ht
  apply linearArea_lower hu.cap hm hk hkn hp hz
  rw [hu.area_eq hkn hm,hu.area_eq hkn hz,testDensity_pow hk hkn (hφ _ hm)
    (hu.pos _ hm) hp (hφ _ hz) ht]
  exact div_le_div_of_nonneg_right
    (rhs_mono hkn hq (hφ _ hz) ht.le (hu.cap.tangent_bound hm hz)) (pow_pos hp _).le

theorem Solves.interior_lower (hu : Solves R k q φ u) (hx : ‖x‖ < R) (hc : ContDiffAt ℝ 4 u x)
    (hk : 1 ≤ k) (hkn : k ≤ n) (hq : 1 ≤ q) (hφ : Positive R φ)
    (ht : ContDiffAt ℝ 2 (testDensity k q φ x (u x) (gradient u x)) 0) (a : E n) :
    area k u x * D2 (testDensity k q φ x (u x) (gradient u x)) 0 a a ≤
      D2 (linearArea k u x) 0 a a := by
  let f := testDensity k q φ x (u x) (gradient u x)
  have hm := mem_disk.mpr hx.le
  have he : (area k u x • f) 0 = linearArea k u x 0 := by
    rw [linearArea_zero (hu.cap.reg x hm) hk hkn,Pi.smul_apply,
      show f 0 = 1 from testDensity_zero hkn (hφ _ hm) (hu.pos _ hm) q _,smul_eq_mul,mul_one]
  have hg : ContDiffAt ℝ 2 (area k u x • f) 0 := contDiffAt_const.smul ht
  have h := local_second hg (linearArea_cd hc k) he (hu.interior_compare hx hk hkn hq hφ) a
  rw [D2_smul ht] at h
  exact h

theorem MaxRadius.interior (hm : MaxRadius R A u x a) (hu : Solves R k q φ u)
    (hc : ContDiffAt ℝ 4 u x) (hx : ‖x‖ < R) (hk : 1 ≤ k) (hkn : k ≤ n)
    (hq : 1 ≤ q) (hφ : Positive R φ) (hc' : 1 ≤ c) (hs : area k u x ≤ c * (Hess w x).det)
    (ht : ContDiffAt ℝ 2 (testDensity k q φ x (u x) (gradient u x)) 0) (hJ : 0 ≤ J)
    (hd : -J ≤ D2 (testDensity k q φ x (u x) (gradient u x)) 0 a a) :
    A ≤ (1+R^2)^2 * c * J := by
  have h1 := hm.interior_upper hu.cap hc hx k
  have h2 := hu.interior_lower hx hc hk hkn hq hφ ht a
  have ha := area_pos hu.cap k hm.mem
  have h3 := mul_le_mul_of_nonneg_left hd ha.le
  have hh := hu.cap.Hess_posDef hm.mem
  have hw := Hess_w_pos x
  have h4 : area k u x ≤ c * slot k (Hess u x) (Hess w x) (Hess w x) :=
    slot_trace_bound hk hkn hh hw hc' hs
  have h5 : 0 < slot k (Hess u x) (Hess w x) (Hess w x) := by
    rw [slot_right hk hkn]
    exact md_pos hh hw _
  have h6 : A * D2 w x a a / w x ≤ c * J := by
    apply le_of_mul_le_mul_right _ h5
    linarith only [h1,h2,h3,mul_le_mul_of_nonneg_right h4 hJ]
  have h7 := w_lower x a
  rw [hm.unit,one_pow] at h7
  have hw' : w x^2 ≤ 1 + R^2 := by rw [w_sq]; gcongr
  have h8 : 0 ≤ c := le_trans zero_le_one hc'
  have hw0 := w_pos x
  calc
    A ≤ (w x ^ 2)^2 * c * J := by
      linarith only [mul_le_mul_of_nonneg_left h7 hm.pos.le,
        mul_le_mul_of_nonneg_left ((div_le_iff₀ hw0).mp h6) (pow_pos hw0 3).le]
    _ ≤ _ := by gcongr

end CapillaryLp

