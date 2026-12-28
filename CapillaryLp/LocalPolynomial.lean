import CapillaryLp.CoefficientSpace
import CapillaryLp.PolytopeDensity
import CapillaryLp.PolytopeExpansion

/-! # The local Steiner polynomial for all compact convex sets -/
noncomputable section

open Set Metric Filter Topology MeasureTheory Module
open scoped ENNReal NNReal RealInnerProductSpace Pointwise

namespace CapillaryLp.Steiner

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {K P : ConvexBody V} {x y u v : V} {r s : ℝ} {d j k l : ℕ} {F W : Set V}

variable [MeasurableSpace V] [BorelSpace V]
variable {B C : ℕ → Measure V}

variable {M : ℝ≥0} {b : ℕ → FiniteMeasure V}


theorem projected_closed {T : Set (ℕ → FiniteMeasure V)} (hc : IsCompact T) :
    IsClosed {P : ConvexBody V | ∃ b ∈ T, Expansion P (fun l => (b l : Measure V))} := by
  let _ := isCompact_iff_compactSpace.mp hc
  let S : Set (ConvexBody V × T) :=
    ⋂ r : ℝ, ⋂ _ : 0 < r, {z | finiteTube z.1 r = finiteSum r z.2.val}
  have hh : IsClosed S := isClosed_iInter fun r => isClosed_iInter fun hr =>
    isClosed_eq ((tube_cont hr).comp continuous_fst)
      ((finiteSum_cont r).comp (continuous_subtypeVal.comp continuous_snd))
  have he : Prod.fst '' S = {P : ConvexBody V | ∃ b ∈ T, Expansion P (fun l => (b l : Measure V))} := by
    ext P
    constructor
    · rintro ⟨⟨P,b⟩,hz,rfl⟩
      exact ⟨b,b.2,expansion_iff.mpr (fun r hr => mem_iInter.mp (mem_iInter.mp hz r) hr)⟩
    rintro ⟨b,hb,he⟩
    exact ⟨(P,⟨b,hb⟩),mem_iInter.mpr fun r =>
      mem_iInter.mpr fun hr => expansion_iff.mp he r hr,rfl⟩
  rw [← he]
  exact isClosedMap_fst_of_compactSpace _ hh

theorem mass_near (K : ConvexBody V) :
    ∀ᶠ P in 𝓝 K, (finiteTube P 1).mass ≤ (finiteTube K 1).mass + 1 := by
  have hh := FiniteMeasure.continuous_mass.comp (tube_cont (V:=V) one_pos)
  exact ((hh.tendsto K).eventually (gt_mem_nhds (lt_add_one _))).mono fun _ h => h.le

theorem exists_expansion (K : ConvexBody V) :
    ∃ B : ℕ → Measure V, Expansion K B := by
  let M := (finiteTube K 1).mass + 1
  let S := {P : ConvexBody V | ∃ b ∈ box V M, Expansion P (fun l => (b l : Measure V))}
  have hh : IsClosed S := projected_closed (box_compact _)
  have he : K ∈ S := by
    by_contra ht
    obtain ⟨P,⟨hp,hm⟩,hP⟩ := poly_in_nhds K
      (inter_mem (hh.isOpen_compl.mem_nhds ht) (mass_near K))
    exact hp ((poly_expansion hP).box_exists hm)
  obtain ⟨b,_,hb⟩ := he
  exact ⟨_,hb⟩

end CapillaryLp.Steiner
