import CapillaryLp.Spectrum

/-! # Monotonicity of mixed discriminants and bounds for the model Hessian -/
noncomputable section

open Set Metric Filter Topology
open scoped RealInnerProductSpace ContDiff

namespace CapillaryLp

variable {n : ℕ} {R : ℝ} {u v : E n → ℝ} {x y : E n}

open Matrix Function
open scoped MatrixOrder

variable {k : ℕ} {A B C D : Mat n}

theorem mixed_mono {U V : Fin n → Mat n} (hu : ∀ i, (U i).PosSemidef)
    (hle : ∀ i, (V i - U i).PosSemidef) :
    mixedDiscriminant U ≤ mixedDiscriminant V := by
  let X (s : Finset (Fin n)) (i : Fin n) := if i ∈ s then V i else U i
  have hp (s : Finset (Fin n)) (i : Fin n) : (X s i).PosSemidef := by
    unfold X
    split
    · simpa only [sub_add_cancel] using (hle i).add (hu i)
    · exact hu i
  have h (s : Finset (Fin n)) : mixedDiscriminant U ≤ mixedDiscriminant (X s) := by
    induction s using Finset.induction_on with
    | empty => simp [X]
    | insert i s hi ih =>
      have he : X (insert i s) = update (X s) i (V i - U i + X s i) := by
        funext j
        by_cases hj : j = i
        · simp [hj,X,hi]
        · simp [hj,X]
      rw [he,mixedDiscriminant_update_add,Function.update_eq_self]
      refine ih.trans (le_add_of_nonneg_left (mixedDiscriminant_nonneg_of_posSemidef ?_))
      intro j
      by_cases hj : j = i
      · rw [hj,update_self]; exact hle i
      · rw [update_of_ne hj]; exact hp _ _
  simpa [X] using h Finset.univ

theorem md_mono (ha : A.PosSemidef) (hb : B.PosSemidef)
    (hac : (C-A).PosSemidef) (hbd : (D-B).PosSemidef) (k : ℕ) :
    md k A B ≤ md k C D := by
  refine mixed_mono (fun i => ?_) (fun i => ?_) <;> unfold copies <;> split <;> assumption

theorem md_mono_left (ha : A.PosSemidef) (hb : B.PosSemidef)
    (hac : (C-A).PosSemidef) (k : ℕ) : md k A B ≤ md k C B :=
  md_mono ha hb hac (by rw [sub_self]; exact PosSemidef.zero) k

theorem md_mono_right (ha : A.PosSemidef) (hb : B.PosSemidef)
    (hbd : (D-B).PosSemidef) (k : ℕ) : md k A B ≤ md k A D :=
  md_mono ha hb (by rw [sub_self]; exact PosSemidef.zero) hbd k

def form (A : Mat n) (x y : E n) := y.ofLp ⬝ᵥ A.mulVec x.ofLp

theorem form_Hess (hu : ContDiffAt ℝ 2 u x) (a b : E n) :
    form (Hess u x) a b = D2 u x a b := Hess_pair hu a b

@[simp] theorem form_one (a b : E n) : form 1 a b = ⟪a,b⟫ := by
  simp [form,EuclideanSpace.inner_eq_star_dotProduct]

@[simp] theorem form_sub (A B : Mat n) (a b : E n) :
    form (A-B) a b = form A a b - form B a b := by
  simp [form,sub_mulVec,dotProduct_sub]

@[simp] theorem form_add (A B : Mat n) (a b : E n) :
    form (A+B) a b = form A a b + form B a b := by
  simp [form,add_mulVec,dotProduct_add]

@[simp] theorem form_smul (t : ℝ) (A : Mat n) (a b : E n) :
    form (t • A) a b = t * form A a b := by
  simp [form,smul_mulVec,dotProduct_smul]

theorem psd_form (hs : A.IsHermitian) (h : ∀ a : E n, 0 ≤ form A a a) : A.PosSemidef := by
  refine PosSemidef.of_dotProduct_mulVec_nonneg hs fun v => ?_
  simpa [form] using h (WithLp.toLp 2 v)

theorem form_nn (ha : A.PosSemidef) (a : E n) : 0 ≤ form A a a := by
  simpa [form] using ha.dotProduct_mulVec_nonneg a.ofLp

theorem w_lower (x a : E n) : ‖a‖^2 ≤ w x^3 * D2 w x a a := by
  have hw := w_pos x
  rw [D2_w,mul_div_cancel₀ _ (by positivity),real_inner_self_eq_norm_sq,w_sq]
  have h : |⟪x,a⟫| ≤ ‖x‖ * ‖a‖ := by simpa using norm_inner_le_norm (𝕜 := ℝ) x a
  have h' := pow_le_pow_left₀ (abs_nonneg _) h 2
  rw [sq_abs,mul_pow] at h'
  linarith

theorem w_upper (x a : E n) : D2 w x a a ≤ ‖a‖^2 := by
  rw [D2_w,real_inner_self_eq_norm_sq,div_le_iff₀ (pow_pos (w_pos _) _)]
  have he : w x ^ 2 ≤ w x ^ 3 := pow_le_pow_right₀ (one_le_w _) (by norm_num)
  linarith [sq_nonneg ⟪x,a⟫,mul_le_mul_of_nonneg_right he (sq_nonneg ‖a‖)]

theorem Hess_w_le_one (x : E n) : (1 - Hess w x).PosSemidef := by
  apply psd_form (isHermitian_one.sub (Hess_w_pos x).isHermitian)
  intro a
  rw [form_sub,form_one,form_Hess (w_smooth.of_le (by simp : (2:WithTop ℕ∞) ≤ ∞)).contDiffAt,
    real_inner_self_eq_norm_sq]
  exact sub_nonneg.mpr (w_upper x a)

theorem one_le_Hess_w (x : E n) : (w x ^ 3 • Hess w x - 1).PosSemidef := by
  apply psd_form (((Hess_w_pos x).smul (pow_pos (w_pos x) 3)).isHermitian.sub isHermitian_one)
  intro a
  rw [form_sub,form_one,form_smul,
    form_Hess (w_smooth.of_le (by simp : (2:WithTop ℕ∞) ≤ ∞)).contDiffAt,real_inner_self_eq_norm_sq]
  exact sub_nonneg.mpr (w_lower x a)

theorem md_w_comparison (ha : A.PosSemidef) (x : E n) (hk : k ≤ n) :
    md k A (Hess w x) ≤ md k A 1 ∧ md k A 1 ≤ (w x^3)^(n-k) * md k A (Hess w x) := by
  refine ⟨md_mono_right ha (Hess_w_pos x).posSemidef (Hess_w_le_one x) _,?_⟩
  rw [← md_smul_right hk]
  exact md_mono_right ha PosSemidef.one (one_le_Hess_w x) _


end CapillaryLp

