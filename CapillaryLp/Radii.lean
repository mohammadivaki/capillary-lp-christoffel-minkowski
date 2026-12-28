import CapillaryLp.ConormalData

/-! # The uniform bound for the sum of the principal radii -/
noncomputable section

open Set Metric Filter Topology
open scoped RealInnerProductSpace ContDiff

namespace CapillaryLp

variable {n : ℕ} {R : ℝ} {u v : E n → ℝ} {x y : E n}

open Matrix
open scoped Matrix.Norms.Elementwise


variable {k : ℕ} {p t δ M : ℝ} {S : Set ℝ} {Q : ℝ → ℝ} {Φ : ℝ → E n → ℝ}

theorem MaxRadius.matrix_le {a : E n} {A : ℝ} (hm : MaxRadius R A u x a)
    (hu : Cap R u) (hy : y ∈ disk n R) :
    (A • Hess w y - Hess u y).PosSemidef := by
  refine psd_form (((Hess_w_pos y).smul hm.pos).isHermitian.sub (hu.Hess_posDef hy).isHermitian)
    fun b => ?_
  rw [form_sub,form_smul,form_Hess (w_cd2 y),form_Hess (hu.reg _ hy)]
  exact sub_nonneg.mpr (hm.bound y hy b)

theorem MaxRadius.trace_le {a : E n} {A : ℝ} (hm : MaxRadius R A u x a)
    (hn : 1 ≤ n) (hu : Cap R u) (hy : y ∈ disk n R) :
    sigma 1 u y ≤ n * A := by
  have he := md_mono_left (hu.Hess_posDef hy).posSemidef (Hess_w_pos y).posSemidef
    (hm.matrix_le hu hy) 1
  rw [md_smul _ hn,md_self,pow_one] at he
  rw [sigma,Nat.choose_one_right,div_le_iff₀ (Hess_w_pos y).det_pos,mul_assoc]
  exact mul_le_mul_of_nonneg_left he (by positivity)

open TraceEstimate

/-- After estimating the trace, bound the quadratic form and the norm of the Hessian. -/
theorem trace_controls_hessian {B : ℝ} (hn : 1 ≤ n) (hu : Cap R u)
    (hy : y ∈ disk n R) (hB : 1 ≤ B) (ht : sigma 1 u y ≤ B) :
    sigma 1 u y ≤ n * B ∧ ‖D2 u y‖ ≤ B ∧ (B • Hess w y - Hess u y).PosSemidef := by
  have hw := Hess_w_pos y
  have hh := hu.Hess_posDef hy
  have hB' := zero_lt_one.trans_le hB
  have hb (a : E n) : form (Hess u y) a a ≤ B * form (Hess w y) a a := by
    have hl := form_le_tr hn hw hh.posSemidef a
    rw [tr_Hess hn] at hl
    exact hl.trans (mul_le_mul_of_nonneg_right ht (form_nn hw.posSemidef a))
  refine ⟨ht.trans (le_mul_of_one_le_left hB'.le (by exact_mod_cast hn)),?_,?_⟩
  · apply bil_norm_le hB'.le (hu.reg.symm hy)
    · intro a
      rw [← form_Hess (hu.reg _ hy)]
      exact form_nn hh.posSemidef a
    intro a
    have ha := hb a
    rw [form_Hess (hu.reg _ hy),form_Hess (w_cd2 y)] at ha
    exact ha.trans (mul_le_mul_of_nonneg_left (w_upper y a) hB'.le)
  refine psd_form ((hw.smul hB').isHermitian.sub hh.isHermitian) fun a => ?_
  rw [form_sub,form_smul]
  exact sub_nonneg.mpr (hb a)

/-- For k = 1 the equation and the upper bound in Lemma 3.1 suffice. -/
theorem DataPath.radius_one (h : DataPath R p S Q Φ) (hR : 0 < R)
    (hn : 1 ≤ n) (hp : p < (1:ℝ)+1) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ t ∈ S, ∀ u, Solves R 1 (Q t) (Φ t) u →
      ∀ x ∈ disk n R, sigma 1 u x ≤ B := by
  obtain ⟨l,H,hl,_,hΦ⟩ := h.bounds
  obtain ⟨C,hC,h₀⟩ := lemma_3_1_integral hR le_rfl hn (by simpa using hp) hl H
  refine ⟨max 1 (C ^ (p-1) * H),le_max_left _ _,?_⟩
  intro t ht u hu x hx
  have hs : support u x ≤ C := (div_le_self (hu.pos _ hx).le (one_le_w x)).trans
    (h₀ u _ _ hu (hΦ _ ht) (h.range _ ht) _ hx)
  have he := h.range t ht
  rw [hu.eqn x hx]
  refine le_max_of_le_right (mul_le_mul ?_ (hΦ _ ht _ hx).2 (h.pos _ ht _ hx).le
    (Real.rpow_nonneg (zero_le_one.trans hC.le) _))
  exact (Real.rpow_le_rpow (support_pos hu.pos _ hx).le hs (sub_nonneg.mpr he.1)).trans
    (Real.rpow_le_rpow_of_exponent_le hC.le (sub_le_sub_right he.2 _))

/-- Lemma 4.1 along a compact path of data, with the corresponding Hessian bound. -/
theorem DataPath.lemma_4_1 (h : DataPath R p S Q Φ) (hR : 0 < R)
    (hk : 1 ≤ k) (hkn : k ≤ n) (hp : p < k+1) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ t ∈ S, ∀ u, Solves R k (Q t) (Φ t) u → EvenOn R u → C4 R u →
      ∀ x ∈ disk n R, sigma 1 u x ≤ n * B ∧ ‖D2 u x‖ ≤ B ∧
        (B • Hess w x - Hess u x).PosSemidef := by
  rcases hk.eq_or_lt with rfl|hk'
  · obtain ⟨B,hB,hmax⟩ := h.radius_one hR hkn (by simpa using hp)
    refine ⟨B,hB,?_⟩
    intro t ht u hu _ _ y hy
    exact trace_controls_hessian hkn hu.cap hy hB (hmax t ht u hu y hy)
  obtain ⟨δ,M,hδ,_,h1⟩ := h.first hR hk hkn hp
  obtain ⟨K,_,hi⟩ := h.interior_bound hR hk hkn hp hδ M
  obtain ⟨_,J,_,hb⟩ := h.boundary_bound hR hk' hkn hp hδ M
  refine ⟨max 1 (max K J),le_max_left _ _,?_⟩
  intro t ht u hu he hd y hy
  obtain ⟨hv,hg⟩ := h1 _ ht _ hu he
  refine trace_controls_hessian (hk.trans hkn) hu.cap hy (le_max_left _ _) (le_max_of_le_right ?_)
  obtain ⟨x,hx,hm⟩ := (disk_compact n R).exists_isMaxOn ⟨y,hy⟩ (sigma_cont hu.cap.reg 1)
  apply (hm hy).trans
  rcases (mem_disk.mp hx).lt_or_eq with hl|hr
  · exact le_max_of_le_left (hi t ht u hu x hl (hd _ hx) (hv _ hx) (hg _ hx) hm)
  exact le_max_of_le_right (hb t ht u hu x hr hd.c3 (hv _ hx) hm).2

theorem DataPath.radius_bound (h : DataPath R p S Q Φ) (hR : 0 < R)
    (hk : 1 ≤ k) (hkn : k ≤ n) (hp : p < k+1) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ t ∈ S, ∀ u, Solves R k (Q t) (Φ t) u → EvenOn R u → C4 R u →
      ∀ x ∈ disk n R, sigma 1 u x ≤ n * B ∧ ‖D2 u x‖ ≤ B ∧
        (B • Hess w x - Hess u x).PosSemidef := by
  exact h.lemma_4_1 hR hk hkn hp

/-- Lemma 4.1, simultaneously for all exponents in the closed interval. -/
theorem lemma_4_1 {φ : E n → ℝ} (hR : 0 < R) (hk : 1 ≤ k) (hkn : k ≤ n)
    (hp : p < k+1) (hφ : C2 R φ) (hpos : Positive R φ) :
    ∃ C : ℝ, 0 < C ∧ ∀ q ∈ Icc 1 p, ∀ u, Solves R k q φ u → EvenOn R u → C4 R u →
      ∀ x ∈ disk n R, sigma 1 u x ≤ C := by
  obtain ⟨B,hB,h⟩ := (constant_path hφ hpos p).radius_bound hR hk hkn hp
  have hn : 0 < n := by omega
  have : 0 < B := zero_lt_one.trans_le hB
  exact ⟨n*B,by positivity,fun q hq u hu he hd x hx => (h q hq u hu he hd x hx).1⟩

end CapillaryLp

