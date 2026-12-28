import CapillaryLp.GroundNormal

/-! # The Gauss map covers precisely the prescribed region of the sphere -/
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

namespace Wide

variable {a b z w₀ : E (n+1)} {c : ℝ} {D : Set (E (n+1))}

theorem normal_segment (h : CapillarySurface θ Γ K ν) (hθ : Angle θ)
    (hq : q ∈ Γ) (hp : e₀ ∈ Γ) (he : ν q = ν e₀) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
    q + t • (e₀ - q) ∈ Γ ∧ ν (q + t • (e₀ - q)) = ν q := by
  have hs := h.outward _ hq
  have hs' := h.outward _ hp
  rw [← he] at hs'
  have hm := (hs.2 _ hs'.1).antisymm (hs'.2 _ hs.1)
  have hc : ν q ∈ supportingNormals K (q + t • (e₀ - q)) := by
    refine ⟨K.convex.add_smul_sub_mem hs.1 hs'.1 ht,fun z hz => ?_⟩
    rw [inner_add_left,real_inner_smul_left,inner_sub_left,hm,sub_self,mul_zero,add_zero]
    exact hs.2 _ hz
  exact contact h hθ hc (h.unit _ hq) (fun _ => h.normal_height hq)

theorem normal_inj (h : CapillarySurface θ Γ K ν) (hθ : Angle θ) :
    InjOn ν Γ := by
  intro q hq p hp he
  obtain ⟨F,_,hl⟩ := h.local_normal_inverse hq
  have hh : F (ν q) = q := hl.self_of_nhdsWithin hq
  have ht : Tendsto (fun t : ℝ => q + t • (p - q)) (𝓝[>] 0) (𝓝 q) :=
    along_zero q (p - q)
  have hs : ∀ᶠ t : ℝ in 𝓝[>] 0, q + t • (p - q) ∈ Γ ∧ ν (q + t • (p - q)) = ν q := by
    filter_upwards [self_mem_nhdsWithin,(eventually_lt_nhds (zero_lt_one : (0:ℝ) < 1)).filter_mono nhdsWithin_le_nhds]
      with t ht ht'
    exact normal_segment h hθ hq hp he ⟨le_of_lt ht,ht'.le⟩
  rw [eventually_nhdsWithin_iff] at hl
  obtain ⟨t,ht,hs,hl⟩ := ((eventually_mem_nhdsWithin (s:=Ioi (0:ℝ))).and (hs.and (ht.eventually hl))).exists
  have hy := hl hs.1
  rw [hs.2,hh,eq_comm,add_eq_left,smul_eq_zero] at hy
  exact (sub_eq_zero.mp (hy.resolve_left (ne_of_gt ht))).symm

theorem normal_bijective (h : CapillarySurface θ Γ K ν) (hθ : Angle θ) :
    BijOn ν Γ (directions n θ) := by
  refine ⟨fun _ hq => ⟨h.unit _ hq,h.normal_height hq⟩,normal_inj h hθ,?_⟩
  intro d hd
  obtain ⟨q,hq,hm⟩ := K.isCompact.exists_isMaxOn K.nonempty
    (show ContinuousOn (fun p => ⟪p,d⟫) (K : Set (E (n+1))) from
      continuousOn_id.inner continuousOn_const)
  have hs : d ∈ supportingNormals K q := ⟨hq,fun _ hz => hm hz⟩
  exact ⟨q,contact h hθ hs hd.1 (fun _ => hd.2)⟩


end Wide

end CapillaryLp
