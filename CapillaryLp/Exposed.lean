import CapillaryLp.Surface
import CapillaryLp.LocalSteiner

/-! # The exposed points of a cap in Euclidean coordinates -/
noncomputable section

open Set Metric Filter Topology
open scoped RealInnerProductSpace ContDiff

namespace CapillaryLp

variable {n : ℕ} {R : ℝ} {u v : E n → ℝ} {x y : E n}

open MeasureTheory Steiner
open scoped ENNReal

variable {K : Solid (n+1)} {z p : Space n} {S : Set (E n)} {k j : ℕ} {r : ℝ}

theorem ambient_inner (a b : Space n) : ⟪ambient n a,ambient n b⟫ = dot a b := by
  change ⟪straight n (WithLp.toLp 2 a),straight n (WithLp.toLp 2 b)⟫ = _
  rw [LinearIsometryEquiv.inner_map_map,WithLp.prod_inner_apply]
  change ⟪a.1,b.1⟫ + ⟪a.2,b.2⟫ = _
  rw [dot,real_inner_comm b.2 a.2]
  rfl

theorem ambient_norm_sq (a : Space n) : ‖ambient n a‖^2 = ‖a.1‖^2 + a.2^2 := by
  rw [← real_inner_self_eq_norm_sq,ambient_inner,dot,real_inner_self_eq_norm_sq,sq a.2]

theorem ambient_volume (W : Set (Space n)) : volume (ambient n '' W) = volume W := by
  rw [← (ambient_preserves n).measure_preimage_emb
    ((ambient n).continuous.measurable.measurableEmbedding (ambient n).injective),
    Set.preimage_image_eq _ (ambient n).injective]

def direction (x : E n) := ambient n (normal x)

theorem direction_unit (x : E n) : ‖direction x‖ = 1 := by
  apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
  rw [direction,ambient_norm_sq,normal_unit,one_pow]

theorem direction_cont (n : ℕ) : Continuous (direction (n := n)) :=
  (ambient n).continuous.comp (normal_smooth n).continuous

theorem direction_inj (n : ℕ) : Function.Injective (direction (n := n)) := by
  intro x y he
  have hh : normal x = normal y := (ambient n).injective he
  exact (show Function.LeftInverse (inverseChart 0) (chart (n:=n) 0) from
    inverse_chart 0).injective (congrArg (· - pole n 0) hh)

theorem direction_meas (n : ℕ) : MeasurableEmbedding (direction (n := n)) :=
  (direction_cont n).measurable.measurableEmbedding (direction_inj n)

theorem inner_direction (z : Space n) (x : E n) :
    ⟪ambient n z,direction x⟫ = plane z x / w x := by rw [direction,ambient_inner,dot_normal]

/-- On the indicated set of normals the exposed face is a singleton. -/
structure Patch (K : Solid (n+1)) (R : ℝ) (u : E n → ℝ) : Prop where
  mem : ∀ x ∈ disk n R, ambient n (point u x) ∈ K
  le : ∀ z, ambient n z ∈ K → ∀ x ∈ disk n R, plane z x ≤ u x
  eq : ∀ z, ambient n z ∈ K → ∀ x ∈ disk n R, plane z x = u x → z = point u x

theorem mem_solid (hn : 0 < n) (hR : 0 < R) (hu : Cap R u) :
    ambient n z ∈ solid R u ↔ z ∈ body R u := by
  change ambient n z ∈ (solid R u : Set (E (n+1))) ↔ _
  rw [coe_solid hn hR hu,(ambient n).injective.mem_set_image]

theorem solid_patch (hn : 0 < n) (hR : 0 < R) (hu : Cap R u) :
    Patch (solid R u) R u where
  mem _ hx := (mem_solid hn hR hu).mpr (hu.point_mem hn hx)
  le _ hz := ((mem_solid hn hR hu).mp hz).2
  eq _ hz _ hx := graph_contact hR hu.reg hu.robin ((mem_solid hn hR hu).mp hz) hx

theorem point_origin (x : E n) : point 0 x = 0 := by
  exact Prod.ext (gradient_const x (0:ℝ)) (by simp [point,height])

theorem origin_patch (n : ℕ) (R : ℝ) : Patch 0 R (0 : E n → ℝ) := by
  have hz (z : Space n) : ambient n z ∈ (0 : Solid (n+1)) ↔ z = 0 := by
    change ambient n z = 0 ↔ _
    exact map_eq_zero_iff _ (ambient n).injective
  constructor
  · intro x _
    rw [hz,point_origin]
  · intro z h x _
    rw [(hz z).mp h]
    simp [plane]
  · intro z h x _ _
    rw [(hz z).mp h,point_origin]

theorem Patch.exposed (h : Patch K R u) (hx : x ∈ disk n R) (hr : 0 < r)
    {q : E (n+1)} :
    q ∈ Convex.supportFaceSet (K : Set (E (n+1))) (r • direction x) ↔
      q = ambient n (point u x) := by
  obtain ⟨z,rfl⟩ := (ambient n).surjective q
  constructor
  · intro hz
    have hh := hz.2 _ (h.mem x hx)
    rw [real_inner_smul_right,real_inner_smul_right,inner_direction,inner_direction,
      plane_point_self,mul_le_mul_iff_right₀ hr,div_le_div_iff_of_pos_right (w_pos x)] at hh
    exact congrArg (ambient n) (h.eq _ hz.1 _ hx (le_antisymm (h.le _ hz.1 _ hx) hh))
  · intro he
    rw [he]
    refine ⟨h.mem _ hx,fun y hy => ?_⟩
    obtain ⟨v,rfl⟩ := (ambient n).surjective y
    rw [real_inner_smul_right,real_inner_smul_right,inner_direction,inner_direction,
      plane_point_self,mul_le_mul_iff_right₀ hr,div_le_div_iff_of_pos_right (w_pos x)]
    exact h.le _ hy _ hx

end CapillaryLp

