import CapillaryLp.SecondDifference
import CapillaryLp.OscBounds

/-! # A fixed family of directions for uniformly elliptic matrices -/
noncomputable section

open Set Metric Filter Topology TauCeti.PDE TauCeti.PDE.Capillary
open scoped NNReal RealInnerProductSpace ContDiff

namespace CapillaryLp.EK

variable {n N : ℕ} {R r S ρ h l L B M K J δ γ θ : ℝ} {α : ℝ≥0} {x y z a b : E n}
    {u : E n → ℝ} {A : E n → Mat n} {f g : Fin N → E n → ℝ}

structure Directions (n : ℕ) (l L : ℝ) where
  N : ℕ
  ξ : Fin N → E n
  lo : ℝ
  hi : ℝ
  θ : ℝ
  C : ℝ
  D : ℝ
  hN : 0 < N
  unit : ∀ i, ‖ξ i‖ = 1
  axes : ∀ i : Fin n, ∃ r, ξ r = e i
  diagonal : ∀ i j : Fin n, i ≠ j → ∃ r, ξ r = (Real.sqrt 2)⁻¹ • (e i + e j)
  hlo : 0 < lo
  hhi : lo ≤ hi
  hθ : 0 ≤ θ
  lt : θ < 1
  hC : 0 < C
  hD : 0 < D
  repr : ∀ P : Mat n, P.IsSymm →
    (∀ v : E n, l * ‖v‖^2 ≤ P.toQuadraticForm' v) →
    (∀ v : E n, P.toQuadraticForm' v ≤ L * ‖v‖^2) →
    ∃ c : Fin N → ℝ, (∀ i, lo ≤ c i ∧ c i ≤ hi) ∧
      ∀ i j, P i j = ∑ r, c r * (ξ r i * ξ r j)
  step : Contraction n N l L lo hi θ C D

theorem directions (hn : 0 < n) (hl : 0 < l) (hL : l ≤ L) :
    Nonempty (Directions n l L) := by
  obtain ⟨N,hN,ξ,b,B,hb,hB,he,ha,hd,hr⟩ := exists_finite_directions_decomp hn hl hL
  obtain ⟨θ,C,D,hθ,ht,hC,hD,hs⟩ := contraction_exists hn hN hl hL hb hB
  exact ⟨⟨N,ξ,b,B,θ,C,D,hN,he,ha,fun i j h => (hd i j h).1,hb,hB,hθ,ht,hC,hD,hr,hs⟩⟩

def pairing (P Q : Mat n) : ℝ := ∑ i, ∑ j, P i j * Q i j

theorem pairing_repr {P : Mat n} {ξ : Fin N → E n} {c : Fin N → ℝ}
    (h : ∀ i j, P i j = ∑ r, c r * (ξ r i * ξ r j)) (Q : Mat n) :
    pairing P Q = ∑ r, c r * form Q (ξ r) (ξ r) := by
  simp only [pairing,h,Finset.sum_mul]
  simp_rw [show ∀ i, ∑ j, ∑ r, c r * (ξ r i * ξ r j) * Q i j =
      ∑ r, ∑ j, c r * (ξ r i * ξ r j) * Q i j from fun _ => Finset.sum_comm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun r _ => ?_
  simp only [form,Matrix.mulVec,dotProduct,Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

structure Planes (R l L K M : ℝ) (u : E n → ℝ) (A : E n → Mat n) : Prop where
  reg : ContDiff ℝ 2 u
  ell : UniformlyEllipticOn (disk n (2*R)) A l L
  sym : ∀ x ∈ disk n (2*R), (A x).IsSymm
  test : ∀ x ∈ disk n (2*R), ∀ y ∈ disk n (2*R),
    pairing (A x) (Hess u x - Hess u y) ≤ K * dist x y
  bound : ∀ x ∈ disk n (2*R), ∀ a : E n, ‖a‖ = 1 → |D2 u x a a| ≤ M

def dd (d : Directions n l L) (u : E n → ℝ) (i : Fin d.N) (x : E n) :=
  D2 u x (d.ξ i) (d.ξ i)

def qq (d : Directions n l L) (u : E n → ℝ) (h : ℝ) (i : Fin d.N) :=
  diff u (d.ξ i) h

theorem Planes.combo (H : Planes R l L K M u A) (d : Directions n l L)
    (hx : x ∈ disk n (2*R)) :
    ∃ c : Fin d.N → ℝ, (∀ i, d.lo ≤ c i ∧ c i ≤ d.hi) ∧
    ∀ y ∈ disk n (2*R), ∑ i, c i * (dd d u i x - dd d u i y) ≤ K * dist x y := by
  obtain ⟨hp,hq⟩ := H.ell.2.2 hx
  obtain ⟨c,hc,he⟩ := d.repr _ (H.sym _ hx) hp fun a => by
    rw [Matrix.toQuadraticForm'_apply,pow_two,← mul_assoc]
    exact (le_abs_self _).trans (hq _ _)
  refine ⟨c,hc,fun y hy => ?_⟩
  have ht := H.test x hx y hy
  rw [pairing_repr he] at ht
  simp_rw [form_sub,form_Hess H.reg.contDiffAt] at ht
  exact ht

end CapillaryLp.EK

