import CapillaryLp.AreaObstruction
import CapillaryLp.DiskIntegralUpper
import CapillaryLp.ReflectedArea
import CapillaryLp.Touch

/-! # The cap bounds and compactness argument for even solutions -/
noncomputable section

open Set Metric Filter Topology
open scoped RealInnerProductSpace ContDiff

namespace CapillaryLp

variable {n : ℕ} {R : ℝ} {u v : E n → ℝ} {x y : E n}

variable {S T Ω : Set (E n)} {F G : E n → E n} {f g : E n → ℝ} {θ : ℝ} {k : ℕ}

open MeasureTheory Steiner
open scoped Pointwise

namespace Double

variable {K : Solid (n+1)} {z w₀ : Space n} {q : E (n+1)} {a b c M p : ℝ}

open scoped ENNReal
variable {W : Set (E (n+1))} {φ : E n → ℝ} {Q l H : ℝ}

variable {U Φ : ℕ → E n → ℝ} {P : ℕ → ℝ}

theorem controls (hn : 0 < n) (hθ : Acute θ) (hk : k ≤ n) (hl : 0 < l)
    (hu : ∀ i, Solves (Real.tan θ) k (P i) (Φ i) (U i))
    (hφ : ∀ i, Between (Real.tan θ) l H (Φ i)) (hp : ∀ i, P i ∈ Icc 1 p)
    (hm : 1 ≤ M) (hb : ∀ i, ∀ x ∈ disk n (Real.tan θ), support (U i) x ≤ M) :
    CapBounds (sequence (Real.tan θ) U) k (vertical n) θ P M p
      (ENNReal.ofReal (l / (n.choose k:ℝ))) (ENNReal.ofReal (H / (n.choose k:ℝ))) := by
  have ht (i : ℕ) := reflected_patch hn hθ.tan_pos (hu i).cap
  have hc : 0 < (n.choose k:ℝ) := by exact_mod_cast Nat.choose_pos hk
  refine ⟨ENNReal.ofReal_pos.mpr (div_pos hl hc),ENNReal.ofReal_ne_top,hm,hp,?_,?_⟩
  · intro i v hv
    obtain ⟨x,hx,rfl⟩ := cap_inclusion n hθ hv
    rw [sequence,patch_support (ht i) hx]
    exact hb i x hx
  exact fun i W hs hw => bounds hk (hu i) (ht i) (hφ i) (hs.trans (cap_inclusion n hθ)) hw

theorem selection_with_exponents (hn : 0 < n) (hR : 0 < R) (hM : 0 ≤ M)
    (hu : ∀ i, Cap R (U i)) (ha : ∀ i, ∀ x ∈ disk n R, U i x ≤ M)
    (hp : ∀ i, P i ∈ Icc 1 p) :
    ∃ Q ∈ Icc 1 p, ∃ (K : Solid (n+1)) (ψ : ℕ → ℕ), StrictMono ψ ∧
      Tendsto (P ∘ ψ) atTop (𝓝 Q) ∧ Tendsto (sequence R (U ∘ ψ)) atTop (𝓝 K) := by
  obtain ⟨Q,hQ,ι,hι,ht⟩ := isCompact_Icc.tendsto_subseq hp
  obtain ⟨K,ψ,hψ,hA⟩ := selection hn hR hM (fun i => hu (ι i)) (fun i => ha (ι i))
  exact ⟨Q,hQ,K,ι ∘ ψ,hι.comp hψ,ht.comp hψ.tendsto_atTop,hA⟩

theorem limit_contradiction (hθ : Acute θ) (hk : 1 ≤ k) (hkn : k ≤ n) (hp : p < k+1)
    (hl : 0 < l) (_hH : 0 < H)
    (hu : ∀ i, Solves (Real.tan θ) k (P i) (Φ i) (U i))
    (he : ∀ i, EvenOn (Real.tan θ) (U i))
    (hφ : ∀ i, Between (Real.tan θ) l H (Φ i)) (hP : ∀ i, P i ∈ Icc 1 p)
    (ht : Tendsto (fun i => U i 0) atTop (𝓝 0)) :
    False := by
  have hn : 0 < n := by omega
  obtain ⟨M,hM,hb⟩ := lemma_3_1_integral hθ.tan_pos hk hkn hp hl H
  have hm := hM.le
  have hmax (i : ℕ) := hb _ _ _ (hu i) (hφ i) (hP i)
  obtain ⟨Q,hQ,K,ψ,hψ,hq,hA⟩ := selection_with_exponents hn hθ.tan_pos (zero_le_one.trans hm)
    (fun i => (hu i).cap) hmax hP
  have hu' (i : ℕ) := (hu (ψ i)).cap
  have hsym (i : ℕ) := reflected_symmetric hn hθ.tan_pos (hu' i) (he (ψ i))
  have hwt := controls hn hθ hkn hl (fun i => hu (ψ i)) (fun i => hφ (ψ i)) (fun i => hP (ψ i))
    hm (fun i x hx => (div_le_self ((hu (ψ i)).pos _ hx).le (one_le_w _)).trans (hmax _ _ hx))
  let L := Submodule.span ℝ (K : Set (E (n+1)))
  have hz : vertical n ∈ Lᗮ := horizontal hn hθ.tan_pos hu' hA (ht.comp hψ.tendsto_atTop)
  let z : Lᗮ := ⟨vertical n,hz⟩
  have hs : 0 < (n.choose k:ℝ) := by exact_mod_cast Nat.choose_pos hkn
  have hc : 0 < 1 - Real.cos θ := sub_pos.mpr (cos_lt_one hθ)
  have hl' := lt_min hl zero_lt_one
  have hm' : L ≠ ⊥ := span_ne_bot hn hθ.tan_pos hu' hA (a:=(min l 1 / (n.choose k:ℝ)) ^
    (1 / (k+1-p:ℝ)) * (1 - Real.cos θ) ^ ((k:ℝ) / (k+1-p:ℝ))) (by positivity)
    (fun i => lemma_3_3 hθ hkn hp hl' (min_le_right _ _) (hP _).2 (hu (ψ i))
      (fun x hx => (min_le_left _ _).trans (hφ _ x hx).1))
  have hm'' : 0 < Module.finrank ℝ L := Submodule.one_le_finrank_iff.mpr hm'
  exact no_horizontal_limit (z:=z) hwt hA hsym hk hθ rfl (vertical_unit n) hm''

theorem positive_height (hθ : Acute θ) (hk : 1 ≤ k) (hkn : k ≤ n) (hp : p < k+1)
    (hl : 0 < l) (hH : 0 < H) :
    ∃ δ > 0, ∀ (u φ : E n → ℝ) (Q : ℝ), Solves (Real.tan θ) k Q φ u →
      EvenOn (Real.tan θ) u → Between (Real.tan θ) l H φ → Q ∈ Icc 1 p → δ ≤ u 0 := by
  by_contra! h
  have hh (i : ℕ) := h (1/((i:ℝ)+1)) (by positivity)
  choose U Φ P hu he hφ hP h0 using hh
  have hh' : Tendsto (fun i => U i 0) atTop (𝓝 0) := squeeze_zero
    (fun i => ((hu i).pos _ (zero_mem_disk n hθ.tan_pos.le)).le)
    (fun i => (h0 i).le) tendsto_one_div_add_atTop_nhds_zero_nat
  exact limit_contradiction hθ hk hkn hp hl hH hu he hφ hP hh'


end Double

end CapillaryLp

