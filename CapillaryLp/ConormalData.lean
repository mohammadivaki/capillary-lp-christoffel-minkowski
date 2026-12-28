import CapillaryLp.TraceInterior
import CapillaryLp.BoundaryMaximum

/-! # The prescribed power and the boundary maximum along the homotopy -/

noncomputable section

open Set Metric Filter Topology
open scoped RealInnerProductSpace ContDiff

namespace CapillaryLp

open TraceEstimate

variable {n k : ℕ} {R p δ q : ℝ} {S : Set ℝ} {Q : ℝ → ℝ} {Φ : ℝ → E n → ℝ}
    {u φ : E n → ℝ} {x : E n}

theorem TraceEstimate.prescribed_conormal (hR : 0 < R)
    (hu : Solves R k q φ u) (hx : ‖x‖ = R) {g : E n → ℝ} (hg : ContDiffAt ℝ 2 g x) :
    R * fderiv ℝ (rhsRoot k q u g) x (mu R x) =
      support u x ^ ((q-1)/k) * (((q-1)/k) * g x + R * fderiv ℝ g x (mu R x)) := by
  let a := (q-1)/k
  let s := support u
  have hm := mem_disk.mpr hx.le
  have hp := support_pos hu.pos _ hm
  have hs : ContDiffAt ℝ 2 s x := support_cd2 (hu.cap.reg x hm)
  have he : fderiv ℝ s x (mu R x) = R⁻¹ * s x := by
    apply (mu_iff hR (cd2_diff hs)).mpr
    unfold s
    rw [lift_support]
    exact hu.cap.robin x hx
  have hd : DifferentiableAt ℝ (rhsRoot k q u g) x :=
    cd2_diff ((hs.rpow_const_of_ne (p:=a) hp.ne').mul hg)
  have hl := (fderiv_line hd (mu R x)).unique
    (((fderiv_line (cd2_diff hs) (mu R x)).rpow_const (p:=a)
      (Or.inl (by simp only [zero_smul,add_zero]; exact hp.ne'))).mul
      (fderiv_line (cd2_diff hg) (mu R x)))
  simp only [zero_smul,add_zero,he] at hl
  have hp' : 0 < s x := hp
  rw [hl,Real.rpow_sub_one hp'.ne']
  change _ = s x ^ a * (a * g x + _)
  field_simp

/-- Uniform estimates for the prescribed power at the boundary. Here A bounds
the root of the datum and B bounds its conormal derivative in absolute value. -/
theorem TraceEstimate.prescribed_bounds {s g a C A B D y : ℝ} (n : ℕ)
    (hR : 0 < R) (hC : 1 ≤ C) (hs : 0 < s) (hs₀ : 1 / s ≤ C) (hs₁ : s ≤ C)
    (hg : 0 < g) (hA : g ≤ A) (hB : |y| ≤ B)
    (hq : 1 ≤ q) (hq' : q ≤ p) (hk : 1 ≤ k) (hp : p < k+1)
    (ha : a = (q-1)/k) (hd : R * D = s ^ a * (a*g + R*y)) :
    C ^ (1-p) ≤ s ^ (q-1) ∧ s ^ a * g ≤ C ^ ((p-1)/k) * A ∧
    R⁻¹ * (((n:ℝ)+1) * (s ^ a * g)) + D ≤ C * (B + (n+2) * R⁻¹ * A) := by
  have hc := zero_lt_one.trans_le hC
  have hk' : (0:ℝ) < k := by exact_mod_cast hk
  have hq₀ := sub_nonneg.mpr hq
  have ha₀ : 0 ≤ a := by rw [ha]; positivity
  have ha₁ : a ≤ (p-1)/k := by rw [ha]; gcongr
  have ha₂ : a ≤ 1 := ha₁.trans ((div_le_one hk').mpr (by linarith))
  have hs' := Real.rpow_le_rpow hs.le hs₁ ha₀
  have hs'' : s ^ a ≤ C := hs'.trans (by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hC ha₂)
  refine ⟨?_,mul_le_mul (hs'.trans (Real.rpow_le_rpow_of_exponent_le hC ha₁)) hA hg.le
    (by positivity),?_⟩
  · have hh := Real.rpow_le_rpow (by positivity) hs₀ hq₀
    rw [one_div,Real.inv_rpow hs.le] at hh
    rw [show 1-p = -(p-1) by ring,Real.rpow_neg hc.le]
    exact (inv_le_comm₀ (by positivity) (by positivity)).mp
      (hh.trans (Real.rpow_le_rpow_of_exponent_le hC (by linarith)))
  have hb := (le_abs_self y).trans hB
  have hb' := (abs_nonneg y).trans hB
  have hm : D ≤ C * (R⁻¹ * A + B) := by
    apply le_of_mul_le_mul_left _ hR
    rw [hd]
    calc
      _ ≤ s ^ a * (A + R*B) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact add_le_add ((mul_le_of_le_one_left hg.le ha₂).trans hA)
          (mul_le_mul_of_nonneg_left hb hR.le)
      _ ≤ C * (A + R*B) := mul_le_mul_of_nonneg_right hs''
        (add_nonneg (hg.trans_le hA).le (by positivity))
      _ = _ := by field_simp
  have hi : R⁻¹ * (((n:ℝ)+1) * (s ^ a * g)) ≤ R⁻¹ * (((n:ℝ)+1) * (C * A)) := by gcongr
  linarith only [hi,hm]

set_option maxHeartbeats 800000 in
theorem DataPath.conormal_data (h : DataPath R p S Q Φ) (hR : 0 < R)
    (hk : 1 ≤ k) (hp : p < k+1) (hδ : 0 < δ) (M : ℝ) :
    ∃ c₁ b K : ℝ, 0 < c₁ ∧ 0 < b ∧ 0 ≤ K ∧ ∀ t ∈ S, ∀ u, Solves R k (Q t) (Φ t) u →
      ∀ x, ‖x‖ = R → u x ∈ Icc δ M →
        let F := rhsRoot k (Q t) u (datumRoot k (Φ t))
        DifferentiableAt ℝ F x ∧ 0 < F x ∧ c₁ ≤ sigma k u x ∧ F x ≤ b ∧
        R⁻¹ * (((n:ℝ)+1) * F x) + fderiv ℝ F x (mu R x) ≤ K := by
  let G (t : ℝ) := datumRoot k (Φ t)
  let V := S ×ˢ disk n R
  have hv : IsCompact V := h.compact.prod (disk_compact n R)
  have hc : ∀ z ∈ V, ContDiffAt ℝ 2 (Function.uncurry G) z :=
    fun z hz => (h.data _ hz.1 _ hz.2).rpow_const_of_ne (h.pos _ hz.1 _ hz.2).ne'
  have hg : ContinuousOn (Function.uncurry G) V :=
    fun z hz => (hc z hz).continuousAt.continuousWithinAt
  have hd : ContinuousOn (fun z : ℝ × E n => fderiv ℝ (G z.1) z.2) V :=
    fun z hz => (cd_partial (F:=G) (y₀:=z.1) (x:=z.2) (hc z hz)).continuousAt.continuousWithinAt
  have hμ : ContinuousOn (fun z : ℝ × E n => mu R z.2) V :=
    ((continuous_iff_continuousAt.mpr fun x => (mu_diff R x).continuousAt).comp
      continuous_snd).continuousOn
  obtain ⟨l,hl,hl'⟩ : ∃ l : ℝ, 0 < l ∧ ∀ z ∈ V, l ≤ Φ z.1 z.2 := by
    by_cases hn : V.Nonempty
    · obtain ⟨z,hz,hm⟩ := hv.exists_isMinOn hn
        (show ContinuousOn (Function.uncurry Φ) V from
          fun _ hy => (h.data _ hy.1 _ hy.2).continuousAt.continuousWithinAt)
      exact ⟨_,h.pos _ hz.1 _ hz.2,fun _ hy => hm hy⟩
    exact ⟨1,one_pos,fun _ hz => (hn ⟨_,hz⟩).elim⟩
  obtain ⟨A₀,hA⟩ := hv.bddAbove_image hg
  obtain ⟨B₀,hB⟩ := hv.bddAbove_image (hd.clm_apply hμ).abs
  let A := max 1 A₀
  let B := max 0 B₀
  let C := max 2 (max (2*M) (Real.sqrt (1+R^2) / δ))
  have hC : 1 ≤ C := (by norm_num : (1:ℝ) ≤ 2).trans (le_max_left _ _)
  have hM : 2*M ≤ C := (le_max_left _ _).trans (le_max_right _ _)
  have hs : Real.sqrt (1+R^2) / δ ≤ C := (le_max_right _ _).trans (le_max_right _ _)
  have hc' := zero_lt_one.trans_le hC
  have ha : 0 < A := zero_lt_one.trans_le (le_max_left _ _)
  have hb : 0 ≤ B := le_max_left _ _
  refine ⟨l * C ^ (1-p),C ^ ((p-1)/k) * A,C * (B + (n+2) * R⁻¹ * A),
    by positivity,by positivity,by positivity,?_⟩
  intro t ht u hu x hx hx'
  have hy := mem_disk.mpr hx.le
  have hz : (t,x) ∈ V := ⟨ht,hy⟩
  have h₀ : 1 / support u x ≤ C := by
    rw [support,one_div,inv_div]
    exact (div_le_div₀ (by positivity) (w_le hy) hδ hx'.1).trans hs
  have h₁ : support u x ≤ C := (div_le_self (hu.pos _ hy).le (one_le_w x)).trans
    (hx'.2.trans (by linarith [hx'.2,hu.pos _ hy]))
  have h₂ : G t x ≤ A := (hA ⟨(t,x),hz,rfl⟩).trans (le_max_right _ _)
  have h₃ : |fderiv ℝ (G t) x (mu R x)| ≤ B :=
    (hB ⟨(t,x),hz,rfl⟩).trans (le_max_right _ _)
  have h₄ : 0 < G t x := Real.rpow_pos_of_pos (h.pos _ ht _ hy) _
  have hg' := family_slice (F:=G) (hc (t,x) hz)
  have hs' := support_pos hu.pos _ hy
  obtain ⟨hs₀,hs₁,hs₂⟩ := prescribed_bounds n hR hC hs' h₀ h₁ h₄ h₂ h₃
    (h.range t ht).1 (h.range t ht).2 hk hp rfl (prescribed_conormal hR hu hx hg')
  refine ⟨cd2_diff (((support_cd2 (hu.cap.reg _ hy)).rpow_const_of_ne (p:=(Q t-1)/k)
    hs'.ne').mul hg'),mul_pos (Real.rpow_pos_of_pos hs' _) h₄,?_,hs₁,hs₂⟩
  rw [hu.eqn x hy,mul_comm]
  exact mul_le_mul hs₀ (hl' (t,x) hz) hl.le (by positivity)

theorem DataPath.boundary_bound (h : DataPath R p S Q Φ) (hR : 0 < R)
    (hk : 2 ≤ k) (hkn : k ≤ n) (hp : p < k+1) (hδ : 0 < δ) (M : ℝ) :
    ∃ c B : ℝ, 0 < c ∧ ∀ t ∈ S, ∀ u, Solves R k (Q t) (Φ t) u → ∀ x, ‖x‖ = R →
      C3 R u → u x ∈ Icc δ M → IsMaxOn (sigma 1 u) (disk n R) x →
      c ≤ rootDirection k (Hess u x) (Hess w x) (muSquare R x) ∧ sigma 1 u x ≤ B := by
  have hk' : 1 ≤ k := by omega
  have hn : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hk₀ : (0:ℝ) < k := by exact_mod_cast hk'
  obtain ⟨c₁,b,K,h₁,hb,hK,hdata⟩ := h.conormal_data hR hk' hp hδ M
  let c₂ := k * b ^ (k-1)
  let c₃ := (n:ℝ)^2 * c₂ ^ ((k:ℝ) / ((k-1:ℕ):ℝ))
  have h₂ : 0 < c₂ := by unfold c₂; positivity
  have h₃ : 0 < c₃ := by unfold c₃; positivity
  have hN : 0 < (n.choose k:ℝ) := by exact_mod_cast Nat.choose_pos hkn
  have hc := Real.rpow_pos_of_pos hN (1 / (k:ℝ))
  obtain ⟨ε,hε,hlow⟩ := conormal_lower hk h₁ h₂ h₃ (inv_pos.mpr hR) hc hK
  refine ⟨ε,K/(R⁻¹ * ε),hε,?_⟩
  intro t ht u hu x hx hd hv hm
  let F := rhsRoot k (Q t) u (datumRoot k (Φ t))
  have he (y) (hy : y ∈ disk n R) : F y ^ k = sigma k u y := by
    unfold F rhsRoot datumRoot
    rw [mul_pow,root_power hk' (support_pos hu.pos _ hy),root_power hk' (h.pos _ ht _ hy),
      Real.rpow_one,hu.eqn y hy]
  obtain ⟨hF,hf,hσ,hb',hD⟩ := hdata t ht u hu x hx hv
  obtain ⟨B⟩ := RankEquation.robin_frame hR hu.cap.reg hu.cap.robin hx
  obtain ⟨hT,hZ,hr,hd₀,hi,hM⟩ := TraceEstimate.boundary hR hk hkn hu.cap hd hx hF hf he hm hb' B
  have ha : 0 ≤ sigma 1 u x := by
    rw [sigma]
    have := area_pos hu.cap 1 (mem_disk.mpr hx.le)
    have := (Hess_w_pos x).det_pos
    positivity
  refine hlow _ _ _ _ _ ha hr hT hZ hd₀ (hi.trans ?_) (hσ.trans hM)
  linarith only [hD]

end CapillaryLp
