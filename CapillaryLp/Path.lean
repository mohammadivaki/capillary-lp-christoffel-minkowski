import CapillaryLp.Noncollapse
import CapillaryLp.Family

/-! # Bounds for a compact path of data -/
noncomputable section

open Set Metric Filter Topology
open scoped RealInnerProductSpace ContDiff

namespace CapillaryLp

variable {n : ℕ} {R : ℝ} {u v : E n → ℝ} {x y : E n}


variable {k : ℕ} {p t δ M : ℝ} {S : Set ℝ} {Q : ℝ → ℝ} {Φ : ℝ → E n → ℝ}

/-- Both the exponent and the prescribed density may vary on the path. -/
structure DataPath (R p : ℝ) (S : Set ℝ) (Q : ℝ → ℝ) (Φ : ℝ → E n → ℝ) : Prop where
  compact : IsCompact S
  range : ∀ t ∈ S, Q t ∈ Icc 1 p
  exponent : ∀ t ∈ S, ContDiffAt ℝ 2 Q t
  data : ∀ t ∈ S, ∀ x ∈ disk n R, ContDiffAt ℝ 2 (Function.uncurry Φ) (t,x)
  pos : ∀ t ∈ S, Positive R (Φ t)

theorem constant_path {φ : E n → ℝ} (h : C2 R φ) (hp : Positive R φ) (p : ℝ) :
    DataPath R p (Icc 1 p) id (fun _ => φ) where
  compact := isCompact_Icc
  range := fun _ h => h
  exponent := fun _ _ => contDiffAt_id
  data := fun t _ x hx => (h _ hx).comp (t,x) contDiffAt_snd
  pos := fun _ _ => hp

theorem DataPath.bounds (h : DataPath R p S Q Φ) :
    ∃ l H : ℝ, 0 < l ∧ 0 < H ∧ ∀ t ∈ S, Between R l H (Φ t) := by
  have hc : ContinuousOn (Function.uncurry Φ) (S ×ˢ disk n R) :=
    fun z hz => (h.data _ hz.1 _ hz.2).continuousAt.continuousWithinAt
  have hs := h.compact.prod (disk_compact n R)
  have he : ContinuousOn (fun z => (Function.uncurry Φ z)⁻¹) (S ×ˢ disk n R) :=
    hc.inv₀ (fun _ hz => (h.pos _ hz.1 _ hz.2).ne')
  obtain ⟨B,hB⟩ := hs.bddAbove_image hc
  obtain ⟨C,hC⟩ := hs.bddAbove_image he
  have hp : 0 < max C 1 := zero_lt_one.trans_le (le_max_right _ _)
  refine ⟨(max C 1)⁻¹,max B 1,inv_pos.mpr hp,zero_lt_one.trans_le (le_max_right _ _),?_⟩
  intro t ht x hx
  have hm : (t,x) ∈ S ×ˢ disk n R := ⟨ht,hx⟩
  have hl : (Φ t x)⁻¹ ≤ C := hC ⟨(t,x),hm,rfl⟩
  exact ⟨(inv_le_comm₀ hp (h.pos t ht x hx)).mpr (hl.trans (le_max_left _ _)),
    (show Φ t x ≤ B from hB ⟨(t,x),hm,rfl⟩).trans (le_max_left _ _)⟩

theorem DataPath.first (h : DataPath R p S Q Φ) (hR : 0 < R)
    (hk : 1 ≤ k) (hkn : k ≤ n) (hp : p < k + 1) :
    ∃ δ M : ℝ, 0 < δ ∧ 1 ≤ M ∧ ∀ t ∈ S, ∀ u, Solves R k (Q t) (Φ t) u → EvenOn R u →
      Between R δ M u ∧ ∀ x ∈ disk n R, ‖gradient u x‖ ≤ M/R := by
  obtain ⟨l,H,hl,hH,hb⟩ := h.bounds
  obtain ⟨δ,M,hδ,hm,hc⟩ := uniform_height (by omega) hR hk hkn hp hl hH
  refine ⟨δ,M,hδ,hm,?_⟩
  intro t ht u hu he
  obtain ⟨h0,h1,h2⟩ := hc u (Φ t) (Q t) hu (hb t ht) (h.range t ht).1 (h.range t ht).2
  exact ⟨fun x hx => ⟨h0.trans (hu.cap.pole_min he hx),h1 x hx⟩,h2⟩

end CapillaryLp

