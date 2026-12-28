import CapillaryLp.PathTest
import CapillaryLp.PathRhs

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

theorem DataPath.radius_bound (h : DataPath R p S Q Φ) (hR : 0 < R)
    (hk : 1 ≤ k) (hkn : k ≤ n) (hp : p < k+1) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ t ∈ S, ∀ u, Solves R k (Q t) (Φ t) u → EvenOn R u → C4 R u →
      ∀ x ∈ disk n R, sigma 1 u x ≤ n * B ∧ ‖D2 u x‖ ≤ B ∧
        (B • Hess w x - Hess u x).PosSemidef := by
  obtain ⟨δ,M,hδ,_,h1⟩ := h.first hR hk hkn hp
  obtain ⟨c,J,hc,_,hb⟩ := h.rhs_bound hkn hδ M
  obtain ⟨K,hK,hi⟩ := h.test_bound hkn hδ M (M/R)
  let B := max ((1+R^2) * c * (J+4*n)) ((1+R^2)^2 * c * K)
  refine ⟨max 1 B,le_max_left _ _,?_⟩
  intro t ht u hu he hd y hy
  obtain ⟨hv,hg⟩ := h1 _ ht _ hu he
  obtain ⟨A,x,a,hm⟩ := exists_maxRadius (by omega) hR hu.cap
  have hx := hm.mem
  obtain ⟨hs,hd'⟩ := hb t ht x hx (u x) (hv _ hx)
  rw [← hu.area_eq hkn hx] at hs hd'
  have ha : A ≤ max 1 B := by
    refine le_trans ?_ (le_max_right _ _)
    rcases (mem_disk.mp hx).lt_or_eq with hl|hr
    · obtain ⟨hcd,hh⟩ := hi t ht x hx (u x) (hv _ hx) (gradient u x) (hg _ hx)
      exact le_max_of_le_right (hm.interior hu (hd _ hx) hl hk hkn
        (h.range t ht).1 (h.pos _ ht) hc hs hcd hK (hh a hm.unit))
    · rw [← h.rim_derivative hR hkn ht hu hr (hd.c3 _ hx)] at hd'
      exact le_max_of_le_left (hm.boundary hR hu.cap hd.c3 hr hk hkn hc hs hd')
  refine ⟨(hm.trace_le (by omega) hu.cap hy).trans (mul_le_mul_of_nonneg_left ha (by positivity)),
    (hm.norm_bound hu.cap hy).trans ha,?_⟩
  have hpsd := (Hess_w_pos y).posSemidef.smul (sub_nonneg.mpr ha)
  have he' := hpsd.add (hm.matrix_le hu.cap hy)
  rwa [sub_smul,sub_add_sub_cancel] at he'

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

