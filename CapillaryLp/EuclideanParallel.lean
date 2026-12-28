import CapillaryLp.GaussResult

/-! # The standard parallel body and its intersection with the half-space -/
noncomputable section

open Set Metric Filter Topology
open scoped RealInnerProductSpace ContDiff

namespace CapillaryLp

variable {n : ℕ} {R : ℝ} {u v : E n → ℝ} {x y : E n}

variable {S T Ω : Set (E n)} {F G : E n → E n} {f g : E n → ℝ} {θ : ℝ} {k : ℕ}

open MeasureTheory

variable {p : ℝ} {φ s : E n → ℝ} {Γ : Set (E (n+1))} {X : E n → Space n}

variable {K : Solid (n+1)} {q d e₀ : E (n+1)} {ν : E (n+1) → E (n+1)}

variable {Y : E n → E (n+1)}

open scoped Pointwise

variable {r t : ℝ} {W : Set (E (n+1))}

def shiftedParallel (K : Solid (n+1)) (θ t : ℝ) : Set (E (n+1)) :=
  (fun q => q - t • (Real.cos θ • vertical n)) '' (K : Set (E (n+1))) +
    t • closedBall (0 : E (n+1)) 1

theorem ambient_mem_image {s : Set (Space n)} {a : Space n} :
    ambient n a ∈ ambient n '' s ↔ a ∈ s :=
  ⟨by rintro ⟨b,hb,hb'⟩; rwa [← (ambient n).injective hb'], fun ha => mem_image_of_mem _ ha⟩

theorem ambient_unit (n : ℕ) :
    ambient n '' unitBody n = closedBall (0 : E (n+1)) 1 := by
  ext q
  obtain ⟨z,rfl⟩ := (ambient n).surjective q
  rw [ambient_mem_image,mem_closedBall,dist_zero_right]
  change ‖z.1‖^2 + z.2^2 ≤ 1 ↔ _
  rw [← ambient_norm_sq]
  have := norm_nonneg (ambient n z)
  constructor <;> intro h <;> nlinarith

theorem ambient_upper (n : ℕ) :
    ambient n '' {z : Space n | 0 ≤ z.2} = upperHalf n := by
  ext q
  obtain ⟨z,rfl⟩ := (ambient n).surjective q
  rw [ambient_mem_image]
  change 0 ≤ z.2 ↔ 0 ≤ ⟪ambient n z,vertical n⟫
  rw [vertical_component]

theorem ambient_parallel (hθ : Acute θ) (hn : 0 < n) (hu : Cap (Real.tan θ) u) (t : ℝ) :
    ambient n '' parallelBody (Real.tan θ) u t =
      shiftedParallel (solid (Real.tan θ) u) θ t := by
  rw [parallelBody,image_add,shiftedParallel,coe_solid hn hθ.tan_pos hu,← ambient_unit,
    ← Set.image_smul,← Set.image_smul,Set.image_image,Set.image_image,Set.image_image,Set.image_image]
  simp only [map_sub,map_smul,pole_angle n hθ]

theorem shifted_cut (hθ : Acute θ) (hn : 0 < n) (hu : Cap (Real.tan θ) u) (ht : 0 < t) :
    (solid (Real.tan θ) (u + t • model (Real.tan θ)) : Set (E (n+1))) =
      shiftedParallel (solid (Real.tan θ) u) θ t ∩ upperHalf n := by
  rw [coe_solid hn hθ.tan_pos (hu.add ((model_cap _ _).smul ht)),
    parallel_cut hn hθ.tan_pos hu ht,Set.image_inter (ambient n).injective,
    ambient_parallel hθ hn hu,ambient_upper]

theorem model_solid (hθ : Acute θ) (hn : 0 < n) :
    (solid (Real.tan θ) (model (n:=n) (Real.tan θ)) : Set (E (n+1))) =
      {q ∈ upperHalf n | ‖q + Real.cos θ • vertical n‖ ≤ 1} := by
  rw [coe_solid hn hθ.tan_pos (model_cap n _),model_body hθ.tan_pos]
  ext q
  obtain ⟨z,rfl⟩ := (ambient n).surjective q
  rw [ambient_mem_image]
  change 0 ≤ z.2 ∧ z + pole n (Real.tan θ) ∈ unitBody n ↔
    0 ≤ ⟪ambient n z,vertical n⟫ ∧ ‖ambient n z + Real.cos θ • vertical n‖ ≤ 1
  rw [vertical_component,← pole_angle n hθ,← map_add]
  have he := ambient_mem_image
    (s:=unitBody n) (a:=z + pole n (Real.tan θ))
  rw [ambient_unit,mem_closedBall,dist_zero_right] at he
  rw [he]


end CapillaryLp

