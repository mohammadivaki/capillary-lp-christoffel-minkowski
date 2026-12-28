import CapillaryLp.TraceInterior
import CapillaryLp.TraceBoundary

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

theorem DataPath.radius_bound (h : DataPath R p S Q Φ) (hR : 0 < R)
    (hk : 1 ≤ k) (hkn : k ≤ n) (hp : p < k+1) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ t ∈ S, ∀ u, Solves R k (Q t) (Φ t) u → EvenOn R u → C4 R u →
      ∀ x ∈ disk n R, sigma 1 u x ≤ n * B ∧ ‖D2 u x‖ ≤ B ∧
        (B • Hess w x - Hess u x).PosSemidef := by
  obtain ⟨δ,M,hδ,_,h1⟩ := h.first hR hk hkn hp
  obtain ⟨c,J,hc,hJ,hb⟩ := h.rhs_bound hkn hδ M
  obtain ⟨K,hK,hi⟩ := h.test_bound hkn hδ M (M/R)
  let A := rimBound n R J
  let B := max (n * c) (max (n * K * (1+R^2)^2 * c) ((k * (A * c) + n * c) * A))
  refine ⟨max 1 B,le_max_left _ _,?_⟩
  intro t ht u hu he hd y hy
  obtain ⟨hv,hg⟩ := h1 _ ht _ hu he
  refine trace_controls_hessian (hk.trans hkn) hu.cap hy (le_max_left _ _) (le_max_of_le_right ?_)
  rcases hk.eq_or_lt with rfl|hk'
  · have hs := (hb t ht y hy (u y) (hv _ hy)).1
    rw [← hu.area_eq hkn hy] at hs
    apply le_max_of_le_left
    rw [sigma,Nat.choose_one_right,div_le_iff₀ (Hess_w_pos y).det_pos,mul_assoc]
    exact mul_le_mul_of_nonneg_left hs (by positivity)
  obtain ⟨x,hx,hm⟩ := (disk_compact n R).exists_isMaxOn ⟨y,hy⟩ (sigma_cont hu.cap.reg 1)
  obtain ⟨hs,hd'⟩ := hb t ht x hx (u x) (hv _ hx)
  rw [← hu.area_eq hkn hx] at hs hd'
  refine (hm hy).trans (le_max_of_le_right ?_)
  rcases (mem_disk.mp hx).lt_or_eq with hl|hr
  · obtain ⟨hcd,hh⟩ := hi t ht x hx (u x) (hv _ hx) (gradient u x) (hg _ hx)
    exact le_max_of_le_left (TraceEstimate.interior hu hl (hd _ hx) hk hkn
      (h.range t ht).1 (h.pos _ ht) hc hs hcd hK hh hm)
  rw [← h.rim_derivative hR hkn ht hu hr (hd.c3 _ hx)] at hd'
  exact le_max_of_le_right (TraceEstimate.boundary hR hu.cap hd.c3 hr hk' hkn hc hs hJ hd' hm)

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

