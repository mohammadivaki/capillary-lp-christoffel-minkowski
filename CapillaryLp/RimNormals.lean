import CapillaryLp.NormalDirections

/-! # The Euclidean normal cone along the contact line -/
noncomputable section

open Set Metric Filter Topology
open scoped RealInnerProductSpace ContDiff

namespace CapillaryLp

variable {n : ℕ} {R : ℝ} {u v : E n → ℝ} {x y : E n}

open MeasureTheory Steiner
open scoped ENNReal

variable {K : Solid (n+1)} {z p : Space n} {S : Set (E n)} {k j : ℕ} {r : ℝ}

variable {f g : E n → ℝ} {e : E n → E (n+1)} {W : Set (E (n+1))}

variable {q d : E (n+1)} {a b : ℝ}

def supportingNormals (K : Solid (n+1)) (q : E (n+1)) :=
  {d | q ∈ Convex.supportFaceSet (K : Set (E (n+1))) d}

theorem solid_upper (hn : 0 < n) (hR : 0 < R) (hu : Cap R u) (hq : q ∈ solid R u) :
    0 ≤ ⟪q,vertical n⟫ := by
  obtain ⟨z,rfl⟩ := (ambient n).surjective q
  rw [vertical_component]
  exact ((mem_solid hn hR hu).mp hq).1

theorem position_vertical (u : E n → ℝ) (x : E n) :
    ⟪position u x,vertical n⟫ = height u x := vertical_component (point u x)

theorem tilted_support (hn : 0 < n) (hR : 0 < R) (hu : Cap R u) (hx : x ∈ disk n R)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hr : 0 < b → ‖x‖ = R) :
    a • direction x - b • vertical n ∈ supportingNormals (solid R u) (position u x) := by
  have hh := solid_patch hn hR hu
  refine ⟨hh.mem _ hx,fun y hy => ?_⟩
  have hm := ((hh.exposed hx one_pos).mpr rfl).2 y hy
  rw [one_smul] at hm
  have hz : b * ⟪position u x,vertical n⟫ = 0 := by
    rcases hb.eq_or_lt with h|h
    · rw [← h,zero_mul]
    rw [position_vertical,height_boundary hu.robin (hr h),mul_zero]
  rw [inner_sub_right,inner_sub_right,real_inner_smul_right,real_inner_smul_right,
    real_inner_smul_right,real_inner_smul_right,hz]
  exact sub_le_sub (mul_le_mul_of_nonneg_left hm ha)
    (mul_nonneg hb (solid_upper hn hR hu hy))

theorem tilted_exposed (hn : 0 < n) (hR : 0 < R) (hu : Cap R u) (hx : x ∈ disk n R)
    (ha : 0 < a) (hb : 0 ≤ b) (hr : 0 < b → ‖x‖ = R)
    (hq : a • direction x - b • vertical n ∈ supportingNormals (solid R u) q) :
    q = position u x := by
  have hh := solid_patch hn hR hu
  have he := hq.2 _ (hh.mem _ hx)
  have hz : b * ⟪ambient n (point u x),vertical n⟫ = 0 := by
    rcases hb.eq_or_lt with h|h
    · rw [← h,zero_mul]
    exact (congrArg (b * ·) ((position_vertical u x).trans
      (height_boundary hu.robin (hr h)))).trans (mul_zero _)
  rw [inner_sub_right,inner_sub_right,real_inner_smul_right _ _ b,real_inner_smul_right _ _ b,
    hz,sub_zero] at he
  refine (hh.exposed hx ha).mp ⟨hq.1,fun y hy => ?_⟩
  exact (((hh.exposed hx ha).mpr rfl).2 y hy).trans
    (he.trans (sub_le_self _ (mul_nonneg hb (solid_upper hn hR hu hq.1))))

theorem rim_normal_cone (hn : 0 < n) (hR : 0 < R) (hu : Cap R u) (hx : ‖x‖ = R) :
    supportingNormals (solid R u) (position u x) =
      {d | ∃ a b : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ d = a • direction x - b • vertical n} := by
  have hm := mem_disk.mpr hx.le
  ext d
  constructor
  · intro hd
    rcases normal_cases hR d with ⟨b,hb,rfl⟩|⟨y,hy,a,b,ha,hb,hr,rfl⟩
    · exact ⟨0,b,le_rfl,hb,by simp⟩
    have he := hu.position_inj hm hy (tilted_exposed hn hR hu hy ha hb hr hd)
    exact ⟨a,b,ha.le,hb,by rw [he]⟩
  · rintro ⟨a,b,ha,hb,rfl⟩
    exact tilted_support hn hR hu hm ha hb fun _ => hx

end CapillaryLp

