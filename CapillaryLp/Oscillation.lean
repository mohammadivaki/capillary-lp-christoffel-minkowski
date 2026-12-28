/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Adapted from PrescribedLp/EKInterior.lean and
PaperLib.Analysis.PDE.MongeAmpere.Sb.EvansKrylovInterior.
The contraction below applies to a finite family of C² functions whose
weighted increments are bounded on a ball. In the application these
functions are second differences at a positive scale.
See LICENSES/Apache-2.0.txt.
-/
import PaperLib.Analysis.PDE.MongeAmpere.Sb.MatrixDecomp
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import TauCeti.Analysis.PDE.Regularity.KrylovSafonov.PowerDecay
import TauCeti.MeasureTheory.Measure.Lebesgue.DyadicCube.Euclidean

/-! # Oscillation of a finite family of subsolutions -/
namespace TauCeti.PDE.Capillary
open Filter InnerProductSpace _root_.MeasureTheory Metric Set Topology
open scoped ENNReal _root_.Matrix RealInnerProductSpace

set_option maxHeartbeats 2400000
/-- Existence of a dyadic cube `Q₀` of level `k` containing `x₀` whose side length `2 ^ k` satisfies
`ρ / (10 √n) < 2 ^ k ≤ ρ / (5 √n)`. -/
private lemma exists_dyadic_cube_scale {n : ℕ} (hn : 0 < n)
    (x₀ : EuclideanSpace ℝ (Fin n)) {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ (k : ℤ) (m : Fin n → ℤ),
      WithLp.ofLp x₀ ∈ dyadicCube k m ∧
      ρ / (10 * √(n : ℝ)) < (2 : ℝ) ^ k ∧ (2 : ℝ) ^ k ≤ ρ / (5 * √(n : ℝ)) := by
  have hsn : 0 < √(n : ℝ) := Real.sqrt_pos.2 (Nat.cast_pos.2 hn)
  let t : ℝ := ρ / (5 * √(n : ℝ))
  have ht : 0 < t := by positivity
  let k : ℤ := ⌊Real.logb 2 t⌋
  refine ⟨k, dyadicIndex k (WithLp.ofLp x₀), mem_dyadicCube_dyadicIndex k (WithLp.ofLp x₀), ?_, ?_⟩
  · have hlt : Real.logb 2 t < (k : ℝ) + 1 := Int.lt_floor_add_one _
    have h2 : t < (2 : ℝ) ^ ((k : ℝ) + 1) := by
      rwa [← Real.logb_lt_iff_lt_rpow one_lt_two ht]
    have hpow : (2 : ℝ) ^ ((k : ℝ) + 1) = 2 * (2 : ℝ) ^ k := by
      rw [Real.rpow_add two_pos, Real.rpow_one, Real.rpow_intCast, mul_comm]
    rw [hpow] at h2
    dsimp [t] at h2
    have : ρ / (10 * √(n : ℝ)) = ρ / (5 * √(n : ℝ)) / 2 := by ring
    linarith
  · have hle : (k : ℝ) ≤ Real.logb 2 t := Int.floor_le _
    have h2 : (2 : ℝ) ^ (k : ℝ) ≤ t := by
      rwa [← Real.le_logb_iff_rpow_le one_lt_two ht]
    rwa [Real.rpow_intCast] at h2

/-- Single-step Evans–Krylov oscillation contraction from `ball x₀ ρ` to `ball x₀ (ρ / 10)`. -/
private lemma evansKrylov_osc_step {n : ℕ} (hn : 0 < n) {lam_H Lam_H : ℝ}
    (hlam_H : 0 < lam_H) (hLam_H : lam_H ≤ Lam_H)
    {N : ℕ} (hN : 0 < N) {β_min β_max : ℝ} (hβmin : 0 < β_min) (hβle : β_min ≤ β_max)
    {C ε ε₀ : ℝ} (hC : 0 < C) (hε : 0 < ε) (hε₀ : 0 < ε₀)
    (hPower : ∀ ⦃lam Lam R : ℝ⦄ ⦃k : ℤ⦄ ⦃m : Fin n → ℤ⦄ ⦃c : EuclideanSpace ℝ (Fin n)⦄
      ⦃a : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ⦄
      ⦃v f : EuclideanSpace ℝ (Fin n) → ℝ⦄,
      c = WithLp.toLp 2 (fun i ↦ ((m i : ℝ) + 2⁻¹) * 2 ^ k) →
      4 * 2 ^ k * √(Fintype.card (Fin n)) ≤ R →
      UniformlyEllipticOn (ball c R) a lam Lam → Lam ≤ (Lam_H / lam_H) * lam →
      ContinuousOn v (closedBall c R) → ContDiffOn ℝ 2 v (ball c R) →
      (∀ x ∈ closedBall c R, 0 ≤ v x) →
      (∀ x ∈ ball c R, ∑ i, ∑ j, a x i j * fderiv ℝ (fderiv ℝ v) x
        (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) ≤ f x) →
      ENNReal.ofReal R * eLpNorm (fun x ↦ (f x)⁺) (Fintype.card (Fin n))
        (volume.restrict (ball c R)) ≤ ENNReal.ofReal (ε₀ * lam) →
      (∃ x ∈ ball c (2 * 2 ^ k * √(Fintype.card (Fin n))), v x ≤ 1) →
      ∀ ⦃t : ℝ⦄, 0 < t → volume ({x | t ≤ v x} ∩ WithLp.ofLp ⁻¹' dyadicCube k m) ≤
        ENNReal.ofReal (C * t ^ (-ε)) *
          volume (WithLp.ofLp ⁻¹' dyadicCube k m : Set (EuclideanSpace ℝ (Fin n))))
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsOpen Ω)
    {w : Fin N → EuclideanSpace ℝ (Fin n) → ℝ}
    {a : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ} {K_g1 K_g2 M₂ : ℝ}
    (hKg1_nn : 0 ≤ K_g1) (hKg2_nn : 0 ≤ K_g2)
    (hw_cd : ∀ r : Fin N, ContDiffOn ℝ 2 (w r) Ω)
    (hell : UniformlyEllipticOn Ω a Lam_H⁻¹ lam_H⁻¹)
    (hsecond : ∀ x ∈ Ω, ∀ r : Fin N, -K_g2 ≤
      ∑ i, ∑ j, a x i j * fderiv ℝ (fderiv ℝ (w r)) x
        (EuclideanSpace.single i 1) (EuclideanSpace.single j 1))
    (hw : ∀ r : Fin N, ∀ x ∈ Ω, |w r x| ≤ M₂)
    (hcontrol : ∀ x ∈ Ω, ∃ β : Fin N → ℝ, (∀ r : Fin N, β_min ≤ β r ∧ β r ≤ β_max) ∧
      ∀ y ∈ Ω, ∑ r : Fin N, β r * (w r x - w r y) ≤ K_g1)
    {x₀ : EuclideanSpace ℝ (Fin n)} {ρ : ℝ} (hρ : 0 < ρ) (hball : ball x₀ ρ ⊆ Ω) :
    let osc : ℝ → ℝ := fun r ↦
      ∑ i : Fin N, (sSup (w i '' ball x₀ r) - sInf (w i '' ball x₀ r))
    let T : ℝ := (2 * (N : ℝ) * C) ^ (ε⁻¹)
    let C₁ : ℝ := (β_max / β_min) * T
    let θ : ℝ := ((N : ℝ) * C₁) / (1 + (N : ℝ) * C₁)
    let A_c : ℝ := (N : ℝ) / β_min
    let B_c : ℝ := (N : ℝ) ^ 2 * C₁ * (2 * Lam_H / ε₀)
    osc (ρ / 10) ≤ θ * osc ρ + A_c * K_g1 + B_c * K_g2 * ρ ^ 2 := by
  intro osc T C₁ θ A_c B_c
  have hLam_pos : 0 < Lam_H := lt_of_lt_of_le hlam_H hLam_H
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.2 hN
  have hβmax : 0 < β_max := lt_of_lt_of_le hβmin hβle
  have hT_pos : 0 < T := Real.rpow_pos_of_pos (by positivity) _
  have hC₁_pos : 0 < C₁ := by dsimp [C₁]; positivity
  -- Bounds and nonemptiness for `w r` on `ball x₀ ρ` and `ball x₀ (ρ / 10)`.
  have hw_bdd : ∀ r : Fin N, ∀ x ∈ ball x₀ ρ, |w r x| ≤ M₂ := fun r x hx ↦ by
    exact hw r x (hball hx)
  have hw_bddAbove : ∀ r : Fin N, ∀ r' : ℝ, 0 < r' → r' ≤ ρ → BddAbove (w r '' ball x₀ r') :=
    fun r r' _ hr' ↦ ⟨M₂, by
      rintro _ ⟨y, hy, rfl⟩
      exact (abs_le.1 (hw_bdd r y (ball_subset_ball hr' hy))).2⟩
  have hw_bddBelow : ∀ r : Fin N, ∀ r' : ℝ, 0 < r' → r' ≤ ρ → BddBelow (w r '' ball x₀ r') :=
    fun r r' _ hr' ↦ ⟨-M₂, by
      rintro _ ⟨y, hy, rfl⟩
      exact (abs_le.1 (hw_bdd r y (ball_subset_ball hr' hy))).1⟩
  have hρ10 : 0 < ρ / 10 := by linarith
  have hρ10_le : ρ / 10 ≤ ρ := by linarith
  let M_hi : Fin N → ℝ := fun r ↦ sSup (w r '' ball x₀ ρ)
  let m_hi : Fin N → ℝ := fun r ↦ sInf (w r '' ball x₀ ρ)
  let M_lo : Fin N → ℝ := fun r ↦ sSup (w r '' ball x₀ (ρ / 10))
  let m_lo : Fin N → ℝ := fun r ↦ sInf (w r '' ball x₀ (ρ / 10))
  have hM_le : ∀ r x, x ∈ ball x₀ ρ → w r x ≤ M_hi r := fun r x hx ↦
    le_csSup (hw_bddAbove r ρ hρ le_rfl) ⟨x, hx, rfl⟩
  have hMlo_le : ∀ r : Fin N, M_lo r ≤ M_hi r := fun r ↦
    csSup_le_csSup (hw_bddAbove r ρ hρ le_rfl) ((nonempty_ball.2 hρ10).image _)
      (image_mono (ball_subset_ball hρ10_le))
  have hmlo_ge : ∀ r : Fin N, m_hi r ≤ m_lo r := fun r ↦
    csInf_le_csInf (hw_bddBelow r ρ hρ le_rfl) ((nonempty_ball.2 hρ10).image _)
      (image_mono (ball_subset_ball hρ10_le))
  -- Dyadic cube `Q₀` containing `x₀` at scale `ρ / (10 √n) < 2 ^ k ≤ ρ / (5 √n)`.
  obtain ⟨k, m, hx₀_Q, hk_lo, hk_hi⟩ := exists_dyadic_cube_scale hn x₀ hρ
  let Q₀ : Set (Fin n → ℝ) := dyadicCube k m
  let Q_euc : Set (EuclideanSpace ℝ (Fin n)) := WithLp.ofLp ⁻¹' Q₀
  let c : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (fun i ↦ ((m i : ℝ) + 2⁻¹) * 2 ^ k)
  let R_c : ℝ := 4 * (2 : ℝ) ^ k * √(Fintype.card (Fin n))
  have hsn : 0 < √(n : ℝ) := Real.sqrt_pos.2 (Nat.cast_pos.2 hn)
  have h2k_pos : (0 : ℝ) < (2 : ℝ) ^ k := zpow_pos two_pos k
  have hRc_pos : 0 < R_c := by
    dsimp [R_c]; rw [Fintype.card_fin]; positivity
  have hRc_le : R_c ≤ ρ := by
    dsimp [R_c]; rw [Fintype.card_fin]
    have hmul : (2 : ℝ) ^ k * √(n : ℝ) ≤ ρ / 5 := by
      have := mul_le_mul_of_nonneg_right hk_hi hsn.le
      calc (2 : ℝ) ^ k * √(n : ℝ) ≤ ρ / (5 * √(n : ℝ)) * √(n : ℝ) := this
        _ = ρ / 5 := by field_simp [hsn.ne']
    linarith
  have hdist_x₀c : dist x₀ c < (2 : ℝ) ^ k * √(n : ℝ) := by
    have h := @dist_toLp_lt_of_mem_dyadicCube (Fin n) _ ⟨⟨0, hn⟩⟩ k m _ _
      hx₀_Q (centre_mem_dyadicCube k m)
    simpa [c, Fintype.card_fin] using h
  have hsub_small : ball x₀ (ρ / 10) ⊆ ball c (2 * (2 : ℝ) ^ k * √(Fintype.card (Fin n))) := by
    intro z hz
    rw [mem_ball, Fintype.card_fin]
    have hmul : ρ / 10 < (2 : ℝ) ^ k * √(n : ℝ) := by
      have := mul_lt_mul_of_pos_right hk_lo hsn
      calc ρ / 10 = ρ / (10 * √(n : ℝ)) * √(n : ℝ) := by field_simp [hsn.ne']
        _ < (2 : ℝ) ^ k * √(n : ℝ) := this
    calc dist z c ≤ dist z x₀ + dist x₀ c := dist_triangle z x₀ c
      _ < ρ / 10 + (2 : ℝ) ^ k * √(n : ℝ) := add_lt_add (mem_ball.1 hz) hdist_x₀c
      _ < 2 * (2 : ℝ) ^ k * √(n : ℝ) := by linarith
  have hsub_big : closedBall c R_c ⊆ ball x₀ ρ := by
    intro z hz
    rw [mem_ball]
    have hmul : (2 : ℝ) ^ k * √(n : ℝ) ≤ ρ / 5 := by
      have := mul_le_mul_of_nonneg_right hk_hi hsn.le
      calc (2 : ℝ) ^ k * √(n : ℝ) ≤ ρ / (5 * √(n : ℝ)) * √(n : ℝ) := this
        _ = ρ / 5 := by field_simp [hsn.ne']
    have hzc : dist z c ≤ 4 * (2 : ℝ) ^ k * √(n : ℝ) := by
      simpa [R_c, Fintype.card_fin] using mem_closedBall.1 hz
    calc dist z x₀ ≤ dist z c + dist c x₀ := dist_triangle z c x₀
      _ = dist z c + dist x₀ c := by rw [dist_comm c x₀]
      _ < 4 * (2 : ℝ) ^ k * √(n : ℝ) + (2 : ℝ) ^ k * √(n : ℝ) :=
          add_lt_add_of_le_of_lt hzc hdist_x₀c
      _ = 5 * ((2 : ℝ) ^ k * √(n : ℝ)) := by ring
      _ ≤ ρ := by linarith
  have hQ_sub : Q_euc ⊆ ball x₀ (ρ / 5) := fun z hz ↦ by
    have hd : dist z x₀ < (2 : ℝ) ^ k * √(n : ℝ) := by
      have h := @dist_toLp_lt_of_mem_dyadicCube (Fin n) _ ⟨⟨0, hn⟩⟩ k m _ _ hz hx₀_Q
      simpa [Fintype.card_fin] using h
    have hmul : (2 : ℝ) ^ k * √(n : ℝ) ≤ ρ / 5 := by
      have := mul_le_mul_of_nonneg_right hk_hi hsn.le
      calc (2 : ℝ) ^ k * √(n : ℝ) ≤ ρ / (5 * √(n : ℝ)) * √(n : ℝ) := this
        _ = ρ / 5 := by field_simp [hsn.ne']
    exact mem_ball.2 (lt_of_lt_of_le hd hmul)
  -- Restrict the coefficient field to the larger ball.
  have ha_ell : UniformlyEllipticOn (ball c R_c) a Lam_H⁻¹ lam_H⁻¹ :=
    hell.mono_set
      (ball_subset_closedBall.trans (hsub_big.trans hball))
  have hκ_eq : lam_H⁻¹ ≤ (Lam_H / lam_H) * Lam_H⁻¹ := by
    field_simp [hlam_H.ne', hLam_pos.ne']; exact le_rfl
  -- Key step: for every `ε_add > 0`, apply `hPower` to each `r : Fin N`, sum the bounds on `Q₀`.
  have hkey_eps : ∀ ε_add : ℝ, 0 < ε_add →
      ∀ s : Fin N, M_hi s - m_lo s ≤
        C₁ * ∑ r : Fin N, ((M_hi r - M_lo r) + ε_add + (2 * Lam_H / ε₀) * K_g2 * ρ ^ 2) +
          (K_g1 / β_min) := fun ε_add hε_add s_idx ↦ by
    let s_val : Fin N → ℝ := fun r ↦
      (M_hi r - M_lo r) + ε_add + (2 * Lam_H / ε₀) * K_g2 * ρ ^ 2
    have hs_pos : ∀ r : Fin N, 0 < s_val r := fun r ↦ by
      have h1 : 0 ≤ M_hi r - M_lo r := sub_nonneg.2 (hMlo_le r)
      have h2 : 0 ≤ (2 * Lam_H / ε₀) * K_g2 * ρ ^ 2 := by positivity
      linarith
    let A_set : Fin N → Set (EuclideanSpace ℝ (Fin n)) := fun r ↦
      { x | T * s_val r ≤ M_hi r - w r x } ∩ Q_euc
    have hCT : C * T ^ (-ε) = (2 * (N : ℝ))⁻¹ := by
      dsimp [T]
      have hinv : ε⁻¹ * (-ε) = -1 := by field_simp [hε.ne']
      rw [← Real.rpow_mul (by positivity), hinv, Real.rpow_neg_one]
      field_simp [hC.ne', hN_pos.ne']
    have hvol_A : ∀ r : Fin N,
        volume (A_set r) ≤ ENNReal.ofReal ((2 * (N : ℝ))⁻¹) * volume Q_euc := fun r ↦ by
      let v : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦ (s_val r)⁻¹ * (M_hi r - w r x)
      have hv_cd : ContDiffOn ℝ 2 v (ball c R_c) := by
        have hsubΩ : ball c R_c ⊆ Ω :=
          ball_subset_closedBall.trans (hsub_big.trans hball)
        exact contDiffOn_const.mul (contDiffOn_const.sub ((hw_cd r).mono hsubΩ))
      have hv_cont : ContinuousOn v (closedBall c R_c) := by
        have hsubΩ : closedBall c R_c ⊆ Ω := hsub_big.trans hball
        exact continuousOn_const.mul (continuousOn_const.sub ((hw_cd r).continuousOn.mono hsubΩ))
      have hv_nn : ∀ x ∈ closedBall c R_c, 0 ≤ v x := fun x hx ↦
        mul_nonneg (inv_nonneg.2 (hs_pos r).le) (sub_nonneg.2 (hM_le r x (hsub_big hx)))
      have hv_pde : ∀ x ∈ ball c R_c,
          ∑ i : Fin n, ∑ j : Fin n, a x i j * fderiv ℝ (fderiv ℝ v) x
            (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) ≤ (s_val r)⁻¹ * K_g2 := by
        intro x hx
        have hxΩ : x ∈ Ω := hball (hsub_big (ball_subset_closedBall hx))
        have hfderiv_eq : fderiv ℝ (fderiv ℝ v) x =
            -((s_val r)⁻¹ • fderiv ℝ (fderiv ℝ (w r)) x) := by
          have h1 : fderiv ℝ v =ᶠ[𝓝 x] fun y ↦ -((s_val r)⁻¹ • fderiv ℝ (w r) y) := by
            filter_upwards [hΩ.mem_nhds hxΩ] with y hy
            have hd := ((hw_cd r).contDiffAt (hΩ.mem_nhds hy)).differentiableAt (by norm_num)
            have : v = fun z ↦ (s_val r)⁻¹ * M_hi r - (s_val r)⁻¹ * w r z := by
              ext z; dsimp [v]; ring
            rw [this]
            have hf1 := ((hd.hasFDerivAt.const_mul (s_val r)⁻¹).const_sub
              ((s_val r)⁻¹ * M_hi r)).fderiv
            simpa [neg_smul] using hf1
          rw [h1.fderiv_eq (𝕜 := ℝ)]
          have hd2 : DifferentiableAt ℝ (fderiv ℝ (w r)) x :=
            ((hw_cd r).fderiv_of_isOpen (m := 1) hΩ (by norm_num)).contDiffAt
              (hΩ.mem_nhds hxΩ) |>.differentiableAt (by norm_num)
          have hf2 := ((hd2.hasFDerivAt.const_smul (s_val r)⁻¹).neg).fderiv
          exact hf2
        simp only [hfderiv_eq, neg_apply, smul_apply, smul_eq_mul]
        have hsum_rew : ∑ i : Fin n, ∑ j : Fin n, a x i j * -((s_val r)⁻¹ *
            fderiv ℝ (fderiv ℝ (w r)) x (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)) =
            (s_val r)⁻¹ * -(∑ i : Fin n, ∑ j : Fin n, a x i j *
              fderiv ℝ (fderiv ℝ (w r)) x (EuclideanSpace.single i 1)
                (EuclideanSpace.single j 1)) := by
          rw [mul_neg, Finset.mul_sum, ← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
          exact Finset.sum_congr rfl fun j _ ↦ by ring
        rw [hsum_rew]
        have hge := hsecond x hxΩ r
        refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.2 (hs_pos r).le)
        linarith only [hge]
      have hf_lp : ENNReal.ofReal R_c *
          eLpNorm (fun _ : EuclideanSpace ℝ (Fin n) ↦ ((s_val r)⁻¹ * K_g2)⁺)
            (Fintype.card (Fin n)) (volume.restrict (ball c R_c)) ≤
          ENNReal.ofReal (ε₀ * Lam_H⁻¹) := by
        have hpos_val : 0 ≤ (s_val r)⁻¹ * K_g2 :=
          mul_nonneg (inv_nonneg.2 (hs_pos r).le) hKg2_nn
        have hposPart : ((s_val r)⁻¹ * K_g2)⁺ = (s_val r)⁻¹ * K_g2 := posPart_eq_self.2 hpos_val
        simp_rw [hposPart]
        have hlp := eLpNorm_const_restrict_ball_le hn c hRc_pos.le hpos_val
        calc ENNReal.ofReal R_c * eLpNorm (fun _ ↦ (s_val r)⁻¹ * K_g2)
                (Fintype.card (Fin n)) (volume.restrict (ball c R_c))
            ≤ ENNReal.ofReal R_c * ENNReal.ofReal ((s_val r)⁻¹ * K_g2 * (2 * R_c)) := by gcongr
          _ = ENNReal.ofReal (R_c * ((s_val r)⁻¹ * K_g2 * (2 * R_c))) :=
                (ENNReal.ofReal_mul hRc_pos.le).symm
          _ ≤ ENNReal.ofReal (ε₀ * Lam_H⁻¹) := by
                refine ENNReal.ofReal_le_ofReal ?_
                have h2Rc : R_c ^ 2 ≤ ρ ^ 2 := pow_le_pow_left₀ hRc_pos.le hRc_le 2
                have hs_ge : (2 * Lam_H / ε₀) * K_g2 * ρ ^ 2 ≤ s_val r := by
                  dsimp [s_val]; linarith [hMlo_le r]
                have hrew : R_c * ((s_val r)⁻¹ * K_g2 * (2 * R_c)) =
                    (2 * K_g2 * R_c ^ 2) / s_val r := by ring
                rw [hrew, div_le_iff₀ (hs_pos r)]
                calc 2 * K_g2 * R_c ^ 2 ≤ 2 * K_g2 * ρ ^ 2 := by gcongr
                  _ = ε₀ * Lam_H⁻¹ * ((2 * Lam_H / ε₀) * K_g2 * ρ ^ 2) := by
                        field_simp [hLam_pos.ne', hε₀.ne']
                  _ ≤ ε₀ * Lam_H⁻¹ * s_val r :=
                        mul_le_mul_of_nonneg_left hs_ge (by positivity)
      have hv_le1 : ∃ x ∈ ball c (2 * 2 ^ k * √(Fintype.card (Fin n))), v x ≤ 1 := by
        obtain ⟨_, ⟨z, hz, rfl⟩, hzw⟩ := exists_lt_of_lt_csSup
          ((nonempty_ball.2 hρ10).image (w r)) (sub_lt_self (M_lo r) hε_add)
        refine ⟨z, hsub_small hz, ?_⟩
        dsimp [v]
        rw [inv_mul_le_iff₀ (hs_pos r), mul_one]
        dsimp [s_val]
        have h2 : 0 ≤ (2 * Lam_H / ε₀) * K_g2 * ρ ^ 2 := by positivity
        linarith
      have hpow := hPower rfl le_rfl ha_ell hκ_eq hv_cont hv_cd hv_nn hv_pde hf_lp hv_le1 hT_pos
      have hset_eq : A_set r = { x | T ≤ v x } ∩ WithLp.ofLp ⁻¹' dyadicCube k m := by
        ext x
        simp only [A_set, Q_euc, Q₀, v, mem_inter_iff, mem_ofPred_eq]
        constructor
        · rintro ⟨h1, h2⟩
          exact ⟨(le_inv_mul_iff₀ (hs_pos r)).2 (by linarith), h2⟩
        · rintro ⟨h1, h2⟩
          exact ⟨by linarith [(le_inv_mul_iff₀ (hs_pos r)).1 h1], h2⟩
      rw [hset_eq]
      exact hpow.trans_eq (by rw [hCT])
    -- Wait: union bound gives `x_* ∈ Q_euc` with `M_hi r - w r x_* < T * s_val r` for all `r`.
    have hQ_pos : 0 < volume Q_euc := by
      rw [show volume Q_euc = volume Q₀ from
        (PiLp.volume_preserving_ofLp (Fin n)).measure_preimage
          (measurableSet_dyadicCube k m).nullMeasurableSet]
      exact volume_dyadicCube_pos k m
    have hQ_fin : volume Q_euc ≠ ∞ := by
      rw [show volume Q_euc = volume Q₀ from
        (PiLp.volume_preserving_ofLp (Fin n)).measure_preimage
          (measurableSet_dyadicCube k m).nullMeasurableSet]
      exact volume_dyadicCube_ne_top k m
    have hex_xstar : ∃ x_s ∈ Q_euc, ∀ r : Fin N, M_hi r - w r x_s < T * s_val r := by
      by_contra hnone
      push Not at hnone
      have hcov : Q_euc ⊆ ⋃ r : Fin N, A_set r := fun x hx ↦ by
        obtain ⟨r, hr⟩ := hnone x hx
        exact mem_iUnion.2 ⟨r, hr, hx⟩
      have hle_vol : volume Q_euc ≤ ENNReal.ofReal (1 / 2 : ℝ) * volume Q_euc :=
        calc volume Q_euc ≤ volume (⋃ r : Fin N, A_set r) := measure_mono hcov
          _ ≤ ∑ r : Fin N, volume (A_set r) := measure_iUnion_fintype_le _ _
          _ ≤ ∑ _r : Fin N, ENNReal.ofReal ((2 * (N : ℝ))⁻¹) * volume Q_euc :=
                Finset.sum_le_sum fun r _ ↦ hvol_A r
          _ = (N : ℝ≥0∞) * (ENNReal.ofReal ((2 * (N : ℝ))⁻¹) * volume Q_euc) := by
                rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          _ = ENNReal.ofReal (1 / 2 : ℝ) * volume Q_euc := by
                rw [← mul_assoc, ← ENNReal.ofReal_natCast,
                  ← ENNReal.ofReal_mul (Nat.cast_nonneg N)]
                congr 2; field_simp [hN_pos.ne']
      have hhalf : ENNReal.ofReal (1 / 2 : ℝ) < 1 := by
        rw [← ENNReal.ofReal_one]
        exact (ENNReal.ofReal_lt_ofReal_iff zero_lt_one).2 (by norm_num)
      have hlt_vol : ENNReal.ofReal (1 / 2 : ℝ) * volume Q_euc < 1 * volume Q_euc := by
        simpa [mul_comm] using ENNReal.mul_lt_mul_right hQ_pos.ne' hQ_fin hhalf
      rw [one_mul] at hlt_vol
      exact (lt_of_le_of_lt hle_vol hlt_vol).false
    obtain ⟨x_s, hx_sQ, hx_s_lt⟩ := hex_xstar
    have hx_s_ball : x_s ∈ ball x₀ ρ := ball_subset_ball (by linarith) (hQ_sub hx_sQ)
    have hx_s_Ω : x_s ∈ Ω := hball hx_s_ball
    obtain ⟨β, hβ_bnd, hβ_eq⟩ := hcontrol x_s hx_s_Ω
    have hpoint : ∀ y ∈ ball x₀ (ρ / 10),
        M_hi s_idx - w s_idx y ≤
          C₁ * ∑ r : Fin N, s_val r + (K_g1 / β_min) := fun y hy ↦ by
      have hy_ball : y ∈ ball x₀ ρ := ball_subset_ball hρ10_le hy
      have hy_Ω : y ∈ Ω := hball hy_ball
      have hsum_le := hβ_eq y hy_Ω
      have hβ_pos : ∀ r : Fin N, 0 < β r := fun r ↦ lt_of_lt_of_le hβmin (hβ_bnd r).1
      have hkey : β s_idx * (M_hi s_idx - w s_idx y) ≤
          ∑ r : Fin N, β r * (M_hi r - w r x_s) + K_g1 := by
        have hsplit_s : ∑ r : Fin N, β r * (w r x_s - w r y) =
            β s_idx * (w s_idx x_s - w s_idx y) +
            ∑ r ∈ Finset.univ.erase s_idx, β r * (w r x_s - w r y) :=
          (Finset.add_sum_erase _ _ (Finset.mem_univ s_idx)).symm
        have hsplit_m : ∑ r : Fin N, β r * (M_hi r - w r x_s) =
            β s_idx * (M_hi s_idx - w s_idx x_s) +
            ∑ r ∈ Finset.univ.erase s_idx, β r * (M_hi r - w r x_s) :=
          (Finset.add_sum_erase _ _ (Finset.mem_univ s_idx)).symm
        have hoff_le : ∑ r ∈ Finset.univ.erase s_idx, β r * (w r y - w r x_s) ≤
            ∑ r ∈ Finset.univ.erase s_idx, β r * (M_hi r - w r x_s) :=
          Finset.sum_le_sum fun r _ ↦
            mul_le_mul_of_nonneg_left (sub_le_sub_right (hM_le r y hy_ball) _) (hβ_pos r).le
        have hneg : ∑ r ∈ Finset.univ.erase s_idx, β r * (w r x_s - w r y) =
            -(∑ r ∈ Finset.univ.erase s_idx, β r * (w r y - w r x_s)) := by
          rw [← Finset.sum_neg_distrib]
          exact Finset.sum_congr rfl fun r _ ↦ by ring
        linarith only [hsum_le, hsplit_s, hsplit_m, hoff_le, hneg]
      have hβsum : ∑ r : Fin N, β r * (M_hi r - w r x_s) ≤ β_max * T * ∑ r : Fin N, s_val r := by
        calc ∑ r : Fin N, β r * (M_hi r - w r x_s)
            ≤ ∑ r : Fin N, β_max * (T * s_val r) := by
                refine Finset.sum_le_sum fun r _ ↦ ?_
                have hnn : 0 ≤ M_hi r - w r x_s := sub_nonneg.2 (hM_le r x_s hx_s_ball)
                exact mul_le_mul (hβ_bnd r).2 (hx_s_lt r).le hnn (hβmin.le.trans hβle)
          _ = β_max * T * ∑ r : Fin N, s_val r := by
                rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun r _ ↦ by ring
      have hdiv : M_hi s_idx - w s_idx y ≤
          (β_max * T * ∑ r : Fin N, s_val r + K_g1) / β s_idx := by
        rw [le_div_iff₀ (hβ_pos s_idx), mul_comm]; linarith only [hkey, hβsum]
      have hnum_nn : 0 ≤ β_max * T * ∑ r : Fin N, s_val r + K_g1 := by
        have hsum_nn : 0 ≤ ∑ r : Fin N, s_val r := Finset.sum_nonneg fun r _ ↦ (hs_pos r).le
        have : 0 ≤ β_max := hβmin.le.trans hβle
        positivity
      calc M_hi s_idx - w s_idx y
          ≤ (β_max * T * ∑ r : Fin N, s_val r + K_g1) / β s_idx := hdiv
        _ ≤ (β_max * T * ∑ r : Fin N, s_val r + K_g1) / β_min :=
              div_le_div_of_nonneg_left hnum_nn hβmin (hβ_bnd s_idx).1
        _ = C₁ * ∑ r : Fin N, s_val r + (K_g1 / β_min) := by dsimp [C₁]; ring
    have hinf_ge : M_hi s_idx - (C₁ * ∑ r : Fin N, s_val r + (K_g1 / β_min)) ≤ m_lo s_idx := by
      refine le_csInf ((nonempty_ball.2 hρ10).image _) ?_
      rintro _ ⟨y, hy, rfl⟩
      linarith [hpoint y hy]
    linarith
  -- Send `ε_add → 0⁺` for each `s`.
  have hkey_zero : ∀ s : Fin N, M_hi s - m_lo s ≤
      C₁ * ∑ r : Fin N, (M_hi r - M_lo r) +
        (N : ℝ) * C₁ * (2 * Lam_H / ε₀) * K_g2 * ρ ^ 2 + (K_g1 / β_min) := fun s ↦ by
    refine le_of_forall_pos_le_add fun δ₀ hδ₀ ↦ ?_
    let ε_add : ℝ := δ₀ / (C₁ * (N : ℝ))
    have hε_add : 0 < ε_add := by positivity
    have h := hkey_eps ε_add hε_add s
    have hsum : ∑ r : Fin N, ((M_hi r - M_lo r) + ε_add + (2 * Lam_H / ε₀) * K_g2 * ρ ^ 2) =
        (∑ r : Fin N, (M_hi r - M_lo r)) + (N : ℝ) * ε_add +
          (N : ℝ) * ((2 * Lam_H / ε₀) * K_g2 * ρ ^ 2) := by
      simp_rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul]
    rw [hsum] at h
    have hCε : C₁ * ((N : ℝ) * ε_add) = δ₀ := by
      dsimp [ε_add]; field_simp [hC₁_pos.ne', hN_pos.ne']
    linarith only [h, hCε]
  -- Sum over `s : Fin N` and use `M_hi r - M_lo r ≤ (M_hi r - m_hi r) - (M_lo r - m_lo r)`.
  have hsum_osc : osc (ρ / 10) ≤ (N : ℝ) * C₁ * (osc ρ - osc (ρ / 10)) +
      (N : ℝ) ^ 2 * C₁ * (2 * Lam_H / ε₀) * K_g2 * ρ ^ 2 + (N : ℝ) * (K_g1 / β_min) := by
    have h1 : osc (ρ / 10) ≤ ∑ s : Fin N, (M_hi s - m_lo s) :=
      Finset.sum_le_sum fun s _ ↦ sub_le_sub_right (hMlo_le s) _
    have h2 : ∑ s : Fin N, (M_hi s - m_lo s) ≤
        (N : ℝ) * (C₁ * ∑ r : Fin N, (M_hi r - M_lo r) +
          (N : ℝ) * C₁ * (2 * Lam_H / ε₀) * K_g2 * ρ ^ 2 + (K_g1 / β_min)) :=
      (Finset.sum_le_sum fun s _ ↦ hkey_zero s).trans_eq (by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul])
    have h3 : ∑ r : Fin N, (M_hi r - M_lo r) ≤ osc ρ - osc (ρ / 10) := by
      dsimp [osc]
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_le_sum fun r _ ↦ by linarith [hmlo_ge r]
    have h4 : (N : ℝ) * C₁ * ∑ r : Fin N, (M_hi r - M_lo r) ≤
        (N : ℝ) * C₁ * (osc ρ - osc (ρ / 10)) :=
      mul_le_mul_of_nonneg_left h3 (by positivity)
    linarith only [h1, h2, h4]
  have hden : 0 < 1 + (N : ℝ) * C₁ := by positivity
  have hrearr : (1 + (N : ℝ) * C₁) * osc (ρ / 10) ≤
      (N : ℝ) * C₁ * osc ρ +
        ((N : ℝ) * (K_g1 / β_min) + (N : ℝ) ^ 2 * C₁ * (2 * Lam_H / ε₀) * K_g2 * ρ ^ 2) := by
    linarith only [hsum_osc]
  have hdiv : osc (ρ / 10) ≤
      ((N : ℝ) * C₁ / (1 + (N : ℝ) * C₁)) * osc ρ +
        ((N : ℝ) * (K_g1 / β_min) +
          (N : ℝ) ^ 2 * C₁ * (2 * Lam_H / ε₀) * K_g2 * ρ ^ 2) / (1 + (N : ℝ) * C₁) := by
    have h : osc (ρ / 10) ≤ ((N : ℝ) * C₁ * osc ρ +
        ((N : ℝ) * (K_g1 / β_min) + (N : ℝ) ^ 2 * C₁ * (2 * Lam_H / ε₀) * K_g2 * ρ ^ 2)) /
        (1 + (N : ℝ) * C₁) :=
      (le_div_iff₀ hden).2 (by rw [mul_comm]; exact hrearr)
    have hsplit_d : ((N : ℝ) * C₁ * osc ρ +
        ((N : ℝ) * (K_g1 / β_min) + (N : ℝ) ^ 2 * C₁ * (2 * Lam_H / ε₀) * K_g2 * ρ ^ 2)) /
        (1 + (N : ℝ) * C₁) =
        ((N : ℝ) * C₁ / (1 + (N : ℝ) * C₁)) * osc ρ +
          ((N : ℝ) * (K_g1 / β_min) +
            (N : ℝ) ^ 2 * C₁ * (2 * Lam_H / ε₀) * K_g2 * ρ ^ 2) / (1 + (N : ℝ) * C₁) := by
      ring
    linarith only [h, hsplit_d]
  have h1le : 1 ≤ 1 + (N : ℝ) * C₁ := by linarith [mul_pos hN_pos hC₁_pos]
  have hrem_nn : 0 ≤ (N : ℝ) * (K_g1 / β_min) +
      (N : ℝ) ^ 2 * C₁ * (2 * Lam_H / ε₀) * K_g2 * ρ ^ 2 := by positivity
  have hrem_le : ((N : ℝ) * (K_g1 / β_min) +
      (N : ℝ) ^ 2 * C₁ * (2 * Lam_H / ε₀) * K_g2 * ρ ^ 2) / (1 + (N : ℝ) * C₁) ≤
      (N : ℝ) * (K_g1 / β_min) + (N : ℝ) ^ 2 * C₁ * (2 * Lam_H / ε₀) * K_g2 * ρ ^ 2 :=
    div_le_self hrem_nn h1le
  dsimp [θ, A_c, B_c]
  have heq : (N : ℝ) * (K_g1 / β_min) = (N : ℝ) / β_min * K_g1 := by ring
  linarith only [hdiv, hrem_le, heq]


noncomputable def osc {n N : ℕ} (u : Fin N → EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (ρ : ℝ) :=
  ∑ i : Fin N, (sSup (u i '' ball x ρ) - sInf (u i '' ball x ρ))

def Contraction (n N : ℕ) (l L b B θ A D : ℝ) : Prop :=
  ∀ (x : EuclideanSpace ℝ (Fin n)) (ρ : ℝ), 0 < ρ →
    ∀ (w : Fin N → EuclideanSpace ℝ (Fin n) → ℝ)
      (a : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ) (K J M : ℝ),
    0 ≤ K → 0 ≤ J → (∀ r, ContDiffOn ℝ 2 (w r) (ball x ρ)) →
    UniformlyEllipticOn (ball x ρ) a l L →
    (∀ y ∈ ball x ρ, ∀ r : Fin N, -J ≤
      ∑ i, ∑ j, a y i j * fderiv ℝ (fderiv ℝ (w r)) y
        (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)) →
    (∀ r, ∀ y ∈ ball x ρ, |w r y| ≤ M) →
    (∀ y ∈ ball x ρ, ∃ β : Fin N → ℝ, (∀ r, b ≤ β r ∧ β r ≤ B) ∧
      ∀ z ∈ ball x ρ, ∑ r : Fin N, β r * (w r y - w r z) ≤ K) →
    osc w x (ρ/10) ≤ θ * osc w x ρ + A * K + D * J * ρ ^ 2

theorem contraction_exists {n N : ℕ} (hn : 0 < n) (hN : 0 < N)
    {l L b B : ℝ} (hl : 0 < l) (hL : l ≤ L) (hb : 0 < b) (hB : b ≤ B) :
    ∃ θ A D, 0 ≤ θ ∧ θ < 1 ∧ 0 < A ∧ 0 < D ∧ Contraction n N l L b B θ A D := by
  have hp := hl.trans_le hL
  have hk : 0 < l⁻¹/L⁻¹ := by positivity
  obtain ⟨C, ε, ε₀, hC, hε, hε₀, hPower⟩ :=
    @exists_volume_setOf_le_inter_dyadicCube_le_rpow_mul (Fin n) _ _ ⟨⟨0, hn⟩⟩ _ hk
  let T := (2 * (N:ℝ) * C) ^ (ε⁻¹)
  let c := (B/b) * T
  have hBp := hb.trans_le hB
  have hc : 0 < c := by unfold c T; positivity
  refine ⟨N*c / (1 + N*c),N/b,N^2*c*(2*l⁻¹/ε₀),by positivity,?_,by positivity,by positivity,?_⟩
  · rw [div_lt_one (by positivity)]; linarith
  intro x ρ hρ w a K J M hK hJ hw ha hs hm he
  have ha' : UniformlyEllipticOn (ball x ρ) a (l⁻¹)⁻¹ (L⁻¹)⁻¹ := by simpa
  exact evansKrylov_osc_step hn (inv_pos.mpr hp) (inv_anti₀ hl hL) hN hb hB
    hC hε hε₀ hPower isOpen_ball hK hJ hw ha' hs hm he hρ (Subset.refl _)

end TauCeti.PDE.Capillary
