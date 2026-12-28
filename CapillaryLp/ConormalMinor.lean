import CapillaryLp.TraceBoundary
import CapillaryLp.TraceProduct

/-! # The omitted minor and the lower bound for the conormal derivative in Lemma 4.1 -/

noncomputable section

open Set Metric Filter Topology Matrix
open scoped RealInnerProductSpace ContDiff Matrix.Norms.Elementwise

namespace CapillaryLp.TraceEstimate

variable {n k : ℕ} {f r : ℝ} {H P Y : Mat n}

/-- With m = det(P) / choose(n,k), the two minors obtained by omitting μ are
(n-k) slot(n-k) / m and k slot(k) / m, of orders k and k-1 respectively. -/
theorem minor_power (hk : 2 ≤ k) (hkn : k ≤ n)
    (hh : H.PosDef) (hp : P.PosDef) (hy : Y.PosSemidef)
    (h₁ : (n:ℝ) * slot 1 H P Y = P.det)
    (he : ∀ j : ℕ, 1 ≤ j → j ≤ n →
      j * r * slot j H P Y + ((n-j:ℕ):ℝ) * slot (n-j) P H Y = md j H P)
    {m : ℝ} (hm : 0 < m) (hm' : m ≤ P.det) :
    ((n-k:ℕ):ℝ) * slot (n-k) P H Y / m ≤
      (n:ℝ)^2 * (k * slot k H P Y / m) ^ ((k:ℝ) / ((k-1:ℕ):ℝ)) := by
  have ht := minor_pos hh hp hy h₁ he (by omega : k-1 < n)
  rw [Nat.sub_add_cancel (by omega : 1 ≤ k)] at ht
  have hv := slot_nn hp.posSemidef hh.posSemidef hy (n-k)
  have hn : (1:ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have hk' : (1:ℝ) ≤ k := by exact_mod_cast (show 1 ≤ k by omega)
  have hd : 0 < (k:ℝ) / ((k-1:ℕ):ℝ) := by
    have : 0 < k-1 := by omega
    positivity
  rcases hkn.eq_or_lt with rfl|hl
  · rw [Nat.sub_self,Nat.cast_zero,zero_mul,zero_div]
    positivity
  have he' := minor_maclaurin hk hl hh hp hy h₁ he
  rw [← slot_next hl] at he'
  have hu : slot (n-k) P H Y / m ≤
      n * (slot k H P Y / m) ^ ((k:ℝ) / ((k-1:ℕ):ℝ)) := by
    apply le_of_pow_le_pow_left₀ (by omega : k-1 ≠ 0) (by positivity)
    rw [mul_pow,root_power (by omega : 1 ≤ k-1) (div_pos ht hm),Real.rpow_natCast]
    refine le_trans ?_ (mul_le_mul_of_nonneg_right
      (le_self_pow₀ hn (by omega : k-1 ≠ 0)) (by positivity))
    rw [div_pow,div_pow,← mul_div_assoc,le_div_iff₀ (by positivity)]
    nth_rw 1 [show m ^ k = m ^ (k-1) * m by
      rw [← pow_succ,Nat.sub_add_cancel (by omega : 1 ≤ k)]]
    rw [← mul_assoc,div_mul_cancel₀ _ (by positivity)]
    calc
      _ ≤ slot (n-k) P H Y ^ (k-1) * P.det := by gcongr
      _ = n * (slot 1 H P Y * slot (n-k) P H Y ^ (k-1)) := by rw [← h₁]; ring
      _ ≤ _ := by gcongr
  rw [mul_div_assoc,sq,mul_assoc]
  refine mul_le_mul (by exact_mod_cast Nat.sub_le n k) (hu.trans ?_) (by positivity) (by positivity)
  have h := le_mul_of_one_le_left ht.le hk'
  gcongr

/-- Expand σₖ along μ, apply the Maclaurin inequality to the omitted minors,
and bound σₖ₋₁(λ|λμ) by k b^(k-1) F^{μμ} for F ≤ b. -/
theorem conormal_minor (hk : 2 ≤ k) (hkn : k ≤ n)
    (hh : H.PosDef) (hp : P.PosDef) (hy : Y.PosSemidef)
    (h₁ : (n:ℝ) * slot 1 H P Y = P.det)
    (he : ∀ j : ℕ, 1 ≤ j → j ≤ n →
      j * r * slot j H P Y + ((n-j:ℕ):ℝ) * slot (n-j) P H Y = md j H P)
    (hr : 0 < r) (hf : 0 < f) (hf' : f ^ k * P.det = (n.choose k:ℝ) * md k H P)
    {b : ℝ} (hb : f ≤ b) :
    let T := f * slot k H P Y / md k H P
    let d := (k:ℝ) / ((k-1:ℕ):ℝ)
    let c₂ := k * b ^ (k-1)
    f ^ k ≤ c₂ * r * T + ((n:ℝ)^2 * c₂ ^ d) * T ^ d := by
  intro T d c₂
  let m := P.det / (n.choose k:ℝ)
  let A := k * slot k H P Y / m
  let E := ((n-k:ℕ):ℝ) * slot (n-k) P H Y / m
  have hN : 1 ≤ (n.choose k:ℝ) := by exact_mod_cast Nat.choose_pos hkn
  have hn := zero_lt_one.trans_le hN
  have hP := hp.det_pos
  have hm : 0 < m := div_pos hP hn
  have hm' : m ≤ P.det := div_le_self hP.le hN
  have hmd : 0 < md k H P := md_pos hh hp k
  have hfk : f ^ k * m = md k H P := by
    unfold m
    rw [← mul_div_assoc,hf',mul_div_cancel_left₀ _ hn.ne']
  have hσ : f ^ k = r * A + E := by
    unfold A E
    rw [← mul_div_assoc,← add_div,eq_div_iff hm.ne',hfk]
    rw [← he k (by omega) hkn]
    ring
  have hE : E ≤ (n:ℝ)^2 * A ^ d := minor_power hk hkn hh hp hy h₁ he hm hm'
  have hT : 0 ≤ T := div_nonneg
    (mul_nonneg hf.le (slot_nn hh.posSemidef hp.posSemidef hy _)) hmd.le
  have hA : A = k * f ^ (k-1) * T := by
    unfold T A
    rw [← hfk]
    have hpow : f ^ (k-1) * f = f ^ k := by
      rw [← pow_succ,Nat.sub_add_cancel (by omega : 1 ≤ k)]
    rw [← hpow]
    field_simp
  have hA' : A ≤ c₂ * T := by
    rw [hA]
    unfold c₂
    gcongr
  have h₀ : 0 ≤ A := by rw [hA]; positivity
  have hc : 0 ≤ c₂ := by have := hf.trans_le hb; unfold c₂; positivity
  have hd : 0 ≤ d := by unfold d; positivity
  calc
    f ^ k = r * A + E := hσ
    _ ≤ r * A + (n:ℝ)^2 * A ^ d := by gcongr
    _ ≤ r * (c₂*T) + (n:ℝ)^2 * (c₂*T) ^ d := by gcongr
    _ = _ := by rw [Real.mul_rpow hc hT]; ring

variable {c₁ c₂ c₃ T Z K c D a κ : ℝ}

/-- Divide the bound for σₖ by the positive conormal derivative T = F^{μμ}. -/
theorem conormal_radius_lower (hk : 2 ≤ k) (h₂ : 0 < c₂) (ht : 0 < T)
    (hσ : c₁ ≤ c₂ * r * T + c₃ * T ^ ((k:ℝ) / ((k-1:ℕ):ℝ))) :
    (c₁ / T - c₃ * T ^ (1 / ((k-1:ℕ):ℝ))) / c₂ ≤ r := by
  have hd : (k:ℝ) / ((k-1:ℕ):ℝ) = 1 / ((k-1:ℕ):ℝ) + 1 := by
    have h : (0:ℝ) < ((k-1:ℕ):ℝ) := by exact_mod_cast (show 0 < k-1 by omega)
    field_simp
    rw [Nat.cast_sub (by omega : 1 ≤ k),Nat.cast_one]
    ring
  rw [hd,Real.rpow_add ht,Real.rpow_one] at hσ
  rw [div_le_iff₀ h₂,sub_le_iff_le_add,div_le_iff₀ ht,add_mul,mul_comm r, mul_assoc c₃]
  exact hσ

/-- At the boundary maximum D = T ∇μ σ₁, κ = cot θ and Z = ∑ F^{ii}.
Substitute the lower bound for the conormal radius in the derivative inequality. -/
theorem conormal_substitution (hk : 2 ≤ k) (h₂ : 0 < c₂) (ht : 0 < T)
    (hκ : 0 < κ) (hz : 0 < Z) (ha : 0 ≤ a)
    (hi : D ≤ K - κ * (a*T + Z*r))
    (hσ : c₁ ≤ c₂ * r * T + c₃ * T ^ ((k:ℝ) / ((k-1:ℕ):ℝ))) :
    D ≤ κ / c₂ * Z * (-c₁ / T + c₃ * T ^ (1 / ((k-1:ℕ):ℝ))) + K := by
  have hr := conormal_radius_lower hk h₂ ht hσ
  calc
    D ≤ K - κ * (a*T + Z*r) := hi
    _ ≤ K - κ * (Z*r) := by gcongr; exact le_add_of_nonneg_left (by positivity)
    _ ≤ K - κ * (Z*((c₁ / T - c₃ * T ^ (1 / ((k-1:ℕ):ℝ))) / c₂)) := by gcongr
    _ = _ := by ring

/-- For T ≤ 1, the term c₃ T^(1/(k-1)) is at most c₃. The trace bound
Z ≥ c > 0 then bounds c₁/T from above. -/
theorem conormal_lower (hk : 2 ≤ k) (h₁ : 0 < c₁) (h₂ : 0 < c₂) (h₃ : 0 < c₃)
    (hκ : 0 < κ) (hc : 0 < c) (hK : 0 ≤ K) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ a r T Z D : ℝ, 0 ≤ a → 0 < r → 0 < T → c ≤ Z →
      0 ≤ D → D ≤ K - κ * (a*T + Z*r) →
      c₁ ≤ c₂ * r * T + c₃ * T ^ ((k:ℝ) / ((k-1:ℕ):ℝ)) →
      ε ≤ T ∧ a ≤ K / (κ * ε) := by
  let ε := min 1 (c₁ / (c₃ + K / (κ / c₂ * c)))
  have he : 0 < ε := by unfold ε; positivity
  refine ⟨ε,he,?_⟩
  intro a r T Z D ha hr ht hz hd hi hσ
  have hz' := hc.trans_le hz
  have htrace : a ≤ K / (κ * T) := by
    rw [le_div_iff₀ (by positivity)]
    linarith only [hd,hi,show 0 ≤ κ * (Z*r) by positivity]
  have hs := hd.trans (conormal_substitution hk h₂ ht hκ hz' ha hi hσ)
  have he' : ε ≤ T := by
    rcases le_total 1 T with h|h
    · exact (min_le_left _ _).trans h
    have hp : T ^ (1 / ((k-1:ℕ):ℝ)) ≤ 1 :=
      Real.rpow_le_one ht.le h (by positivity)
    have hdiv : c₁ / T - c₃ * T ^ (1 / ((k-1:ℕ):ℝ)) ≤ K / (κ / c₂ * Z) := by
      rw [le_div_iff₀ (by positivity)]
      rw [neg_div] at hs
      linarith only [hs]
    have hb : c₁ / T ≤ c₃ + K / (κ / c₂ * c) := by
      have hb₁ := mul_le_of_le_one_right h₃.le hp
      have hb₂ : K / (κ / c₂ * Z) ≤ K / (κ / c₂ * c) := by gcongr
      linarith only [hb₁,hb₂,hdiv]
    refine (min_le_right _ _).trans ?_
    rwa [div_le_iff₀ (by positivity),mul_comm,← div_le_iff₀ ht]
  refine ⟨he',htrace.trans ?_⟩
  gcongr

end CapillaryLp.TraceEstimate
