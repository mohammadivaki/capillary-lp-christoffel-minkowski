import CapillaryLp.DistanceLimit

/-! # Inscribed polytopes in the Hausdorff metric -/
noncomputable section

open Set Metric Filter Topology MeasureTheory Module
open scoped ENNReal NNReal RealInnerProductSpace Pointwise

namespace CapillaryLp.Steiner

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {K P : ConvexBody V} {x y u v : V} {r s : ℝ} {d j k l : ℕ} {F W : Set V}


theorem inscribed (K : ConvexBody V) (hr : 0 < r) :
    ∃ P : ConvexBody V, Convex.IsPolytope (P : Set V) ∧ P ≤ K ∧ dist P K ≤ r := by
  obtain ⟨S,hS,hf,hb⟩ := K.isCompact.finite_cover_balls hr
  have hn : S.Nonempty := by
    obtain ⟨x,hx⟩ := K.nonempty
    obtain ⟨y,hy,_⟩ := mem_iUnion₂.mp (hb hx)
    exact ⟨y,hy⟩
  let P : ConvexBody V :=
    ⟨convexHull ℝ S,convex_convexHull _ _,hf.isCompact_convexHull ℝ,hn.convexHull⟩
  have he : P ≤ K := convexHull_min hS K.convex
  refine ⟨P,⟨hf.toFinset,by rw [Set.Finite.coe_toFinset]; rfl⟩,he,?_⟩
  rw [← P.hausdorffDist_coe]
  refine hausdorffDist_le_of_infDist hr.le (fun x hx => ?_) (fun x hx => ?_)
  · rw [infDist_zero_of_mem (he hx)]
    exact hr.le
  obtain ⟨y,hy,hy'⟩ := mem_iUnion₂.mp (hb hx)
  exact (infDist_le_dist_of_mem (show y ∈ P from subset_convexHull ℝ S hy)).trans
    (mem_ball.mp hy').le

theorem poly_in_nhds (K : ConvexBody V) {S : Set (ConvexBody V)} (hS : S ∈ 𝓝 K) :
    ∃ P ∈ S, Convex.IsPolytope (P : Set V) := by
  obtain ⟨r,hr,hb⟩ := nhds_basis_closedBall.mem_iff.mp hS
  obtain ⟨P,hP,_,hp⟩ := inscribed K hr
  exact ⟨P,hb hp,hP⟩

end CapillaryLp.Steiner
