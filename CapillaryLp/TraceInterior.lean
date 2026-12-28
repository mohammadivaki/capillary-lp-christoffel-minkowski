import CapillaryLp.TraceLaplacian
import CapillaryLp.TraceNorm

/-! # The bound at an interior maximum in Lemma 4.1 -/

noncomputable section

open Set Metric Filter Topology Matrix
open scoped RealInnerProductSpace ContDiff Matrix.Norms.Elementwise

namespace CapillaryLp.TraceEstimate

variable {n k : ℕ} {R C A B D q : ℝ} {u φ g : E n → ℝ} {x : E n}

def interiorConstant (n : ℕ) (C b A B D : ℝ) :=
  n * C * A + n * C * A + C^2 * b^2 * A + 2 * C * b * B + n * C * D

theorem lower {s y a b r N P Z L : ℝ}
    (hs : 0 < s) (hC : 1 ≤ C) (hs₀ : 1 / s ≤ C) (hs₁ : s ≤ C)
    (hy : 0 < y) (hy' : y ≤ A) (ha : 0 ≤ a) (ha' : a ≤ 1) (hr : 0 ≤ r)
    (hb : 0 < b) (hB : 0 < B) (hD : 0 ≤ D)
    (hP : P ≤ b^2) (hZ : -(b*B) ≤ Z) (hL : -(n*D) ≤ L)
    (he : -N = -a * s ^ (a-1) * y * r + n * a * s ^ a * y +
      a * (1-a) * s ^ (a-2) * P * y - 2 * a * s ^ (a-1) * Z - s ^ a * L) :
    n * (s ^ a * y) - N ≤ interiorConstant n C b A B D := by
  have hc := zero_lt_one.trans_le hC
  have hA := hy.trans_le hy'
  have hu : s ^ a ≤ C := (Real.rpow_le_rpow hs.le hs₁ ha).trans
    (by simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hC ha')
  have hp (t z : ℝ) (ht : t ≤ 0) (hz : -t ≤ z) : s ^ t ≤ C ^ z := by
    refine le_trans ?_ (Real.rpow_le_rpow_of_exponent_le hC hz)
    have h := Real.rpow_le_rpow (by positivity) hs₀ (neg_nonneg.mpr ht)
    rwa [one_div,Real.inv_rpow hs.le,Real.rpow_neg hs.le,inv_inv] at h
  have hv : s ^ (a-1) ≤ C := by simpa using hp (a-1) 1 (by linarith) (by linarith)
  have hw : s ^ (a-2) ≤ C^2 := by simpa using hp (a-2) 2 (by linarith) (by linarith)
  have h₀ : n * (s ^ a * y) ≤ n * C * A := by rw [← mul_assoc]; gcongr
  have h₁ : -a * s ^ (a-1) * y * r ≤ 0 := by
    rw [neg_mul,neg_mul,neg_mul,neg_nonpos]; positivity
  have h₂ : n * a * s ^ a * y ≤ n * C * A := by
    apply le_trans (b := n * (1:ℝ) * C * A)
    · gcongr
    simp
  have h₃ : a * (1-a) * s ^ (a-2) * P * y ≤ C^2 * b^2 * A := by
    have h' := sub_nonneg.mpr ha'
    have h'' : a * (1-a) ≤ 1 := (mul_le_of_le_one_left h' ha').trans (by linarith)
    refine le_trans (b := a * (1-a) * s ^ (a-2) * b^2 * y) ?_ ?_
    · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hP (by positivity)) hy.le
    refine le_trans (b := 1 * C^2 * b^2 * A) ?_ (by simp)
    gcongr
  have h₄ : -(2 * a * s ^ (a-1) * Z) ≤ 2 * C * b * B := by
    rw [← mul_neg]
    have hz : -Z ≤ b*B := by linarith
    refine (mul_le_mul_of_nonneg_left hz (by positivity)).trans ?_
    refine le_trans (b := 2 * (1:ℝ) * C * (b*B)) ?_ (by ring_nf; exact le_rfl)
    gcongr
  have h₅ : -(s ^ a * L) ≤ n * C * D := by
    rw [← mul_neg]
    have hl : -L ≤ n*D := by linarith
    refine (mul_le_mul_of_nonneg_left hl (by positivity)).trans ?_
    refine le_trans (b := C * (n * D)) ?_ (by ring_nf; exact le_rfl)
    gcongr
  unfold interiorConstant
  linarith only [he,h₀,h₁,h₂,h₃,h₄,h₅]

def datumRoot (k : ℕ) (φ : E n → ℝ) (x : E n) := φ x ^ (1 / (k:ℝ))

set_option maxHeartbeats 600000 in
theorem interior (hu : Solves R k q φ u) (hx : ‖x‖ < R)
    (hc : ContDiffAt ℝ 4 u x) (hk : 1 ≤ k) (hkn : k ≤ n) (hq : 1 ≤ q) (hq' : q < k+1)
    (hφ : Positive R φ) (hg : ContDiffAt ℝ 2 (datumRoot k φ) x)
    (hC : 1 ≤ C) (hs₀ : 1 / support u x ≤ C) (hs₁ : support u x ≤ C)
    {b : ℝ} (hb : 0 < b) (hB : 0 < B) (hD : 0 ≤ D)
    (hs : gradPair (support u) (support u) x ≤ b^2)
    (h₀ : datumRoot k φ x ≤ A)
    (h₁ : gradPair (datumRoot k φ) (datumRoot k φ) x ≤ B^2)
    (h₂ : -(n*D) ≤ laplace (datumRoot k φ) x)
    (hm : IsMaxOn (sigma 1 u) (disk n R) x) :
    (n.choose k:ℝ) ^ (1 / (k:ℝ)) * sigma 1 u x ≤ interiorConstant n C b A B D := by
  let a := (q-1)/k
  let s := support u
  let g := datumRoot k φ
  let F := rhsRoot k q u g
  have hp := support_pos hu.pos
  have hy := mem_disk.mpr hx.le
  have hf : ContDiffAt ℝ 2 F x :=
    ((support_cd2 (hu.cap.reg _ hy)).rpow_const_of_ne (hp _ hy).ne').mul hg
  have hpos : Positive R F := fun _ hz => mul_pos (Real.rpow_pos_of_pos (hp _ hz) _)
    (Real.rpow_pos_of_pos (hφ _ hz) _)
  have he (y) (hz : y ∈ disk n R) : F y ^ k = sigma k u y := by
    unfold F rhsRoot g datumRoot
    rw [mul_pow,root_power hk (hp _ hz),root_power hk (hφ _ hz),Real.rpow_one,hu.eqn y hz]
  refine (laplace_inequality hu.cap hx hc hk hkn hf hpos he hm).trans ?_
  have hσ : 0 ≤ sigma 1 u x := by
    have := area_pos hu.cap 1 hy
    have := (Hess_w_pos x).det_pos
    rw [sigma,Nat.choose_one_right]
    positivity
  have hk' : (0:ℝ) < k := by exact_mod_cast hk
  have ha := div_nonneg (sub_nonneg.mpr hq) hk'.le
  have ha' : a ≤ 1 := (div_le_one hk').mpr (by linarith)
  refine lower (hp _ hy) hC hs₀ hs₁ (Real.rpow_pos_of_pos (hφ _ hy) _) h₀ ha ha' hσ hb hB hD
    hs (pair_lower hb hB hs h₁) h₂ ?_
  have hh := laplace_expansion hk hkn (hu.cap.reg _ hy) (hp _ hy) hg q
  apply mul_left_cancel₀ hk'.ne'
  rw [mul_neg,← neg_mul,hh]
  generalize support u x ^ ((q-1)/k-1) = t
  generalize support u x ^ ((q-1)/k-2) = z
  generalize support u x ^ ((q-1)/k) = p
  field_simp
  ring

end CapillaryLp.TraceEstimate


namespace CapillaryLp

open TraceEstimate

variable {n k : ℕ} {R p δ : ℝ} {S : Set ℝ} {Q : ℝ → ℝ} {Φ : ℝ → E n → ℝ}

set_option maxHeartbeats 600000 in
theorem DataPath.interior_bound (h : DataPath R p S Q Φ) (hR : 0 < R)
    (hk : 1 ≤ k) (hkn : k ≤ n) (hp : p < k+1) (hδ : 0 < δ) (M : ℝ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ t ∈ S, ∀ u, Solves R k (Q t) (Φ t) u → ∀ x, ‖x‖ < R →
      ContDiffAt ℝ 4 u x → u x ∈ Icc δ M → ‖gradient u x‖ ≤ M/R →
      IsMaxOn (sigma 1 u) (disk n R) x → sigma 1 u x ≤ K := by
  let G (t : ℝ) := datumRoot k (Φ t)
  let V := S ×ˢ disk n R
  have hn := hk.trans hkn
  have hv : IsCompact V := h.compact.prod (disk_compact n R)
  have hc : ∀ z ∈ V, ContDiffAt ℝ 2 (Function.uncurry G) z :=
    fun z hz => (h.data z.1 hz.1 z.2 hz.2).rpow_const_of_ne (p:=1/(k:ℝ))
      (h.pos z.1 hz.1 z.2 hz.2).ne'
  obtain ⟨A,hA⟩ := hv.bddAbove_image
    (show ContinuousOn (Function.uncurry G) V from
      fun z hz => (hc z hz).continuousAt.continuousWithinAt)
  obtain ⟨B,hB,hg⟩ := pair_family hn hv hc
  obtain ⟨D,hD,hl⟩ := laplace_family hn hv hc
  let C := max 1 (max (2*M) (Real.sqrt (1+R^2) / δ))
  let b := C / (R / Real.sqrt (1+R^2))
  have hC : 1 ≤ C := le_max_left _ _
  have hM : 2*M ≤ C := (le_max_left _ _).trans (le_max_right _ _)
  have hs : Real.sqrt (1+R^2) / δ ≤ C := (le_max_right _ _).trans (le_max_right _ _)
  have hc' := zero_lt_one.trans_le hC
  have hb : 0 < b := by unfold b; positivity
  let c := (n.choose k:ℝ) ^ (1 / (k:ℝ))
  have hk' : (0:ℝ) < n.choose k := by exact_mod_cast Nat.choose_pos hkn
  have hck : 0 < c := Real.rpow_pos_of_pos hk' _
  refine ⟨max 0 (interiorConstant n C b A B D / c),le_max_left _ _,?_⟩
  intro t ht u hu x hx hd hu' hg' hm
  have hy := mem_disk.mpr hx.le
  have hz : (t,x) ∈ V := ⟨ht,hy⟩
  have h₀ : 1 / support u x ≤ C := by
    rw [support,one_div,inv_div]
    exact (div_le_div₀ (by positivity) (w_le hy) hδ hu'.1).trans hs
  have h₁ : support u x ≤ C := (div_le_self (hu.pos _ hy).le (one_le_w x)).trans
    (hu'.2.trans (by linarith [hu'.2,hu.pos _ hy]))
  have hroot : ContDiffAt ℝ 2 (datumRoot k (Φ t)) x := family_slice (F:=G)
    (y₀:=t) (x:=x) (hc (t,x) hz)
  have he : datumRoot k (Φ t) x ≤ A := hA ⟨(t,x),hz,rfl⟩
  have hd' : gradPair (support u) (support u) x ≤ b^2 :=
    support_gradient_bound hn hR hu.cap hy hu'.2 hg' hM
  have hi := TraceEstimate.interior hu hx hd hk hkn (h.range t ht).1
    ((h.range t ht).2.trans_lt hp) (h.pos _ ht) hroot hC h₀ h₁ hb hB hD
    hd' he (hg (t,x) hz) (hl (t,x) hz) hm
  exact le_max_of_le_right ((le_div_iff₀ hck).mpr ((mul_comm _ _).le.trans hi))

end CapillaryLp
