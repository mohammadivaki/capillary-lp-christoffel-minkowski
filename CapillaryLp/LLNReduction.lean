import CapillaryLp.IndexDerivative
import Mathlib.Analysis.Normed.Operator.Compact.Basic

/-! # The reduction of Section 6 on the full closure of the open set -/
noncomputable section

open Set Metric Filter Topology Dynamics

namespace CapillaryLp.LLN

variable {X Y Z : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {U : Set X} {E : ℝ × X → Y} {J : Y →L[ℝ] Z} {P : X → X →L[ℝ] Z}
    {p q : ℝ} {x x₀ : X} {D : X →L[ℝ] Y}

section
variable (E J P)

def remainder (z : ℝ × X) : Z := J (E z) - P z.2 z.2

def K (z : ℝ × X) : X := (P z.2).inverse (remainder E J P z)

def Φ (q : ℝ) (s : X) : X := s + K E J P (q,s)

def fixedMap (z : ℝ × X) : X := -K E J P z

/-- PaperLib uses the fixed point index of minus K for the degree of Id + K. -/
def degree (U : Set X) (q : ℝ) : ℤ := leraySchauderIndex (fun x => fixedMap E J P (q,x)) U

def normalized (x : X) : Y →L[ℝ] X := (P x).inverse ∘L J

end

theorem phi_eq (hi : (P x).IsInvertible) :
    Φ E J P q x = normalized J P x (E (q,x)) := by
  simp [Φ,K,remainder,hi.inverse_apply_self,normalized]

theorem fixed_iff (hi : (P x).IsInvertible) (hj : J.IsInvertible) :
    fixedMap E J P (q,x) = x ↔ E (q,x) = 0 := by
  have he : fixedMap E J P (q,x) = x ↔ Φ E J P q x = 0 := by
    change -K E J P (q,x) = x ↔ x + K E J P (q,x) = 0
    rw [eq_comm,eq_neg_iff_add_eq_zero]
  rw [he,phi_eq hi,normalized,ContinuousLinearMap.comp_apply]
  exact ⟨fun h => hj.injective ((hi.inverse.injective (h.trans
    (map_zero _).symm)).trans (map_zero _).symm),fun h => by rw [h,map_zero,map_zero]⟩


theorem phi_zero_iff (hi : (P x).IsInvertible) (hj : J.IsInvertible) :
    Φ E J P q x = 0 ↔ E (q,x) = 0 := by
  rw [← fixed_iff hi hj]
  change x + K E J P (q,x) = 0 ↔ -K E J P (q,x) = x
  rw [← eq_neg_iff_add_eq_zero,eq_comm]

variable [CompleteSpace X]

theorem K_continuousOn (he : ContinuousOn E (Icc 1 p ×ˢ closure U))
    (hc : ContinuousOn P (closure U)) (hi : ∀ x ∈ closure U, (P x).IsInvertible) :
    ContinuousOn (K E J P) (Icc 1 p ×ˢ closure U) := by
  have hp := hc.comp (continuous_snd.continuousOn (s:=Icc 1 p ×ˢ closure U))
    (fun _ hz => hz.2)
  have ht : ContinuousOn (fun z : ℝ × X => (P z.2).inverse) (Icc 1 p ×ˢ closure U) := by
    intro z hz
    exact ((hi _ hz.2).contDiffAt_map_inverse (n:=0)).continuousAt.comp_continuousWithinAt (f:=P ∘ Prod.snd) (hp z hz)
  exact ht.clm_apply ((J.continuous.comp_continuousOn he).sub (hp.clm_apply continuous_snd.continuousOn))

theorem derivative_formula (ho : IsOpen U) (hx : x₀ ∈ U)
    (hc : ContinuousOn P (closure U)) (hi : ∀ x ∈ closure U, (P x).IsInvertible)
    (hz : E (1,x₀) = 0) (hd : HasFDerivAt (fun x => E (1,x)) D x₀) :
    HasFDerivAt (Φ E J P 1) (normalized J P x₀ ∘L D) x₀ := by
  have hm := ho.mem_nhds hx
  have ht := hc.continuousAt (mem_of_superset hm subset_closure)
  have he : ContinuousAt (fun x => (P x).inverse) x₀ :=
    ((hi x₀ (subset_closure hx)).contDiffAt_map_inverse (n:=0)).continuousAt.comp ht
  have hn : ContinuousAt (normalized J P) x₀ := he.clm_comp continuousAt_const
  apply (Index.derivative_at_zero hd hz hn).congr_of_eventuallyEq
  filter_upwards [hm] with x hx'
  exact phi_eq (hi x (subset_closure hx'))

end CapillaryLp.LLN
