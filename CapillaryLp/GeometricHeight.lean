import CapillaryLp.RotationalHeight
import CapillaryLp.ReflectedSequence

/-! # The uniform height estimates in Section 3 -/
noncomputable section

open Set Metric Filter Topology
open scoped RealInnerProductSpace ContDiff

namespace CapillaryLp

variable {n : ℕ} {R : ℝ} {u v : E n → ℝ} {x y : E n}

variable {S T Ω : Set (E n)} {F G : E n → E n} {f g : E n → ℝ} {θ : ℝ} {k : ℕ}

open MeasureTheory

variable {p : ℝ} {φ s : E n → ℝ} {Γ : Set (E (n+1))} {X : E n → Space n}

variable {K : Solid (n+1)} {q d e₀ : E (n+1)} {ν : E (n+1) → E (n+1)}

variable {a b l H Q : ℝ}

theorem lemma_3_1_surface (hn : 0 < n) (hθ : Acute θ) (hk : k ≤ n) (hp : p < k+1)
    (hl : 0 < l) (_hH : 0 < H) :
    ∃ M : ℝ, 1 < M ∧ ∀ (Γ : Set (E (n+1))) (φ s : E n → ℝ) (Q : ℝ),
      PrescribedSurface θ k Q φ s Γ → Between (Real.tan θ) l H φ →
      1 ≤ Q → Q ≤ p → ∀ x ∈ disk n (Real.tan θ), s x ≤ M := by
  by_cases hk' : 1 ≤ k
  · obtain ⟨M,hm,hb⟩ := lemma_3_1_integral hθ.tan_pos hk' hk hp hl H
    refine ⟨_,hm,fun Γ φ s Q h hφ hQ hQ' x hx => ?_⟩
    have hu := h.solves hn hθ hk
    have ht := (div_le_self (hu.pos _ hx).le (one_le_w x)).trans
      (hb _ _ _ hu hφ ⟨hQ,hQ'⟩ x hx)
    change support (lift s) x ≤ M at ht
    simpa only [support_lift] using ht
  have hz : k = 0 := by omega
  rw [hz,Nat.cast_zero] at hp
  exact ⟨2,by norm_num,fun _ _ _ _ _ _ h₀ h₁ => False.elim (by linarith)⟩

theorem lemma_3_3_surface (hn : 0 < n) (hθ : Acute θ) (hk : k ≤ n) (hp : p < k+1)
    (hl : 0 < l) (hl' : l ≤ 1) (hQ : Q ≤ p) (h : PrescribedSurface θ k Q φ s Γ)
    (hφ : ∀ x ∈ disk n (Real.tan θ), l ≤ φ x) :
    ∃ x ∈ disk n (Real.tan θ),
      (l / (n.choose k:ℝ)) ^ (1 / (k+1-p:ℝ)) *
        (1 - Real.cos θ) ^ ((k:ℝ) / (k+1-p:ℝ)) ≤ s x := by
  simpa only [support_lift] using lemma_3_3 hθ hk hp hl hl' hQ (h.solves hn hθ hk) hφ

/-- The uniform bounds in Theorem 3.11 in the affine chart. -/
theorem theorem_3_11 (hθ : Acute θ) (hk : 1 ≤ k) (hkn : k ≤ n) (hp : p < k+1)
    (hl : 0 < l) (hH : 0 < H) :
    ∃ δ M : ℝ, 0 < δ ∧ 1 < M ∧ ∀ (Γ : Set (E (n+1))) (φ s : E n → ℝ) (Q : ℝ),
      PrescribedSurface θ k Q φ s Γ → EvenSurface Γ → Between (Real.tan θ) l H φ →
      1 ≤ Q → Q ≤ p → IsGreatest ((fun q => ⟪q,vertical n⟫) '' Γ) (s 0) ∧
        δ ≤ s 0 ∧ Between (Real.tan θ) (δ * Real.cos θ) M s := by
  have hn : 0 < n := by omega
  obtain ⟨δ,hδ,hd⟩ := Double.positive_height hθ hk hkn hp hl hH
  obtain ⟨M,hm,hb⟩ := lemma_3_1_surface hn hθ hkn hp hl hH
  refine ⟨δ,M,hδ,hm,fun Γ φ s Q h he hφ hQ hQ' => ?_⟩
  have hu := h.solves hn hθ hkn
  have hev := h.even he
  have h0 := hd _ _ _ hu hev hφ ⟨hQ,hQ'⟩
  refine ⟨h.support.height hθ.tan_pos,by simpa only [lift,w_zero,one_mul] using h0,
    fun x hx => ⟨?_,hb _ _ _ _ h hφ hQ hQ' _ hx⟩⟩
  rw [← Real.inv_sqrt_one_add_tan_sq hθ.cos_pos,← div_eq_mul_inv]
  have hi := div_le_div₀ (hu.pos _ hx).le (h0.trans (hu.cap.pole_min hev hx)) (w_pos x) (w_le hx)
  exact hi.trans_eq (congrFun (support_lift s) x)

theorem theorem_3_4 (hθ : Acute θ) (hk : 1 ≤ k) (hkn : k ≤ n) (hp : p < k+1)
    (hl : 0 < l) (hH : 0 < H) :
    ∃ δ M : ℝ, 0 < δ ∧ 1 < M ∧ ∀ (Γ : Set (E (n+1))) (φ s : E n → ℝ) (Q : ℝ),
      PrescribedSurface θ k Q φ s Γ → RotationalSurface Γ → Between (Real.tan θ) l H φ →
      1 ≤ Q → Q ≤ p → IsGreatest ((fun q => ⟪q,vertical n⟫) '' Γ) (s 0) ∧
        δ ≤ s 0 ∧ Between (Real.tan θ) (δ * Real.cos θ) M s := by
  have hn : 0 < n := by omega
  obtain ⟨M,hm,hb⟩ := lemma_3_1_surface hn hθ hkn hp hl hH
  have hl' := lt_min hl zero_lt_one
  have hd := Rotation.heightConstant_pos hθ hkn hl' hH hm.le p
  refine ⟨_,M,hd,hm,fun Γ φ s Q h he hφ hQ hQ' => ?_⟩
  have hmax := hb _ _ _ _ h hφ hQ hQ'
  obtain ⟨K,ν,hΓ⟩ := h.surface
  obtain ⟨u,hu,hs,rfl,_⟩ := hΓ.parametrization hθ hn
  have hv := h.solves hn hθ hkn
  have heq := hu.supports.unique h.support
  have hu' : EqOn u (lift s) (disk n (Real.tan θ)) := by
    intro x hx
    exact (congrFun (lift_support u) x).symm.trans (congrArg (w x * ·) (heq hx))
  have hf : Solves (Real.tan θ) k Q φ u := by
    refine ⟨hu,fun _ hx => (hv.pos _ hx).trans_eq (hu' hx).symm,fun x hx => ?_⟩
    rw [heq hx,← support_lift s,← hv.eqn x hx]
    unfold sigma area mixedHess
    rw [disk_Hess_eq hθ.tan_pos hu.reg hv.cap.reg hu' hx]
  have h0 := Rotation.explicit_height hθ hk hkn hp hl' (min_le_right _ _) hH hm.le
    ⟨hQ,hQ'⟩ hf hs he (fun x hx => ⟨(min_le_left _ _).trans (hφ x hx).1,(hφ x hx).2⟩)
    (fun x hx => (heq hx).le.trans (hmax _ hx))
  have hl₀ := h0.trans_eq (hu' (zero_mem_disk n hθ.tan_pos.le))
  refine ⟨h.support.height hθ.tan_pos,by simpa only [lift,w_zero,one_mul] using hl₀,
    fun x hx => ⟨?_,hmax _ hx⟩⟩
  rw [← Real.inv_sqrt_one_add_tan_sq hθ.cos_pos,← div_eq_mul_inv]
  have hi := div_le_div₀ (hv.pos _ hx).le (hl₀.trans (hv.cap.pole_min (h.even he.even) hx))
    (w_pos x) (w_le hx)
  exact hi.trans_eq (congrFun (support_lift s) x)

end CapillaryLp
