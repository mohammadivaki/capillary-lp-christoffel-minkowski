import CapillaryLp.Supporting

/-! # The error in the supporting inequality for variable coefficients -/
noncomputable section

open Set Metric Filter Topology TauCeti.PDE TauCeti.PDE.Capillary
open scoped NNReal RealInnerProductSpace ContDiff

namespace CapillaryLp.EK

variable {n N : ℕ} {R r S ρ h l L B M K J δ γ θ : ℝ} {α : ℝ≥0} {x y z a b : E n}
    {u : E n → ℝ} {A : E n → Mat n} {f g : Fin N → E n → ℝ}

open DiskSpace Matrix
open scoped Matrix.Norms.Elementwise

variable {k : ℕ} {X Y P Q : Mat n} {V W : Set (Mat n)}

theorem md_lip (k : ℕ) (hv : IsCompact V) (hw : IsCompact W) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ X ∈ V, ∀ P ∈ W, ∀ Q ∈ W,
      md k X Q - md k X P ≤ B * dist P Q := by
  obtain ⟨B,hB⟩ := compact_lipschitz (hv.prod hw)
    (f:=fun z : Mat n × Mat n => md k z.1 z.2) (fun _ _ => md_cd contDiffAt_fst contDiffAt_snd k)
  refine ⟨B,B.coe_nonneg,fun X hx P hp Q hq => ?_⟩
  have he := hB.dist_le_mul (X,Q) ⟨hx,hq⟩ (X,P) ⟨hx,hp⟩
  rw [Prod.dist_eq] at he
  refine (le_abs_self _).trans ?_
  simpa [Real.dist_eq,dist_comm Q P] using he

theorem slot_bound (hk : 1 ≤ k) (hkn : k ≤ n) (hv : IsCompact V) (hw : IsCompact W) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ X ∈ V, ∀ P ∈ W, ∀ Y ∈ V ∪ {1}, slot k X P Y ≤ B := by
  have hc : Continuous (fun z : (Mat n × Mat n) × Mat n => slot k z.1.1 z.1.2 z.2) :=
    ((slot_continuous hk hkn).comp continuous_fst).clm_apply continuous_snd
  obtain ⟨B,hB⟩ := ((hv.prod hw).prod (hv.union (isCompact_singleton (x:=1)))).exists_bound_of_continuousOn
    hc.continuousOn
  refine ⟨max B 0,le_max_right _ _,fun X hx P hp Y hy => ?_⟩
  exact (le_abs_self _).trans ((hB ((X,P),Y) ⟨⟨hx,hp⟩,hy⟩).trans (le_max_left _ _))

theorem form_bound (hv : IsCompact V) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ X ∈ V, ∀ a : E n, ‖a‖ = 1 → |form X a a| ≤ B := by
  have hc : Continuous (fun z : Mat n × E n => form z.1 z.2 z.2) := by
    simp_rw [← inner_act]
    exact (((action n).continuous.comp continuous_fst).clm_apply continuous_snd).inner continuous_snd
  obtain ⟨B,hB⟩ := (hv.prod (isCompact_sphere (0:E n) 1)).exists_bound_of_continuousOn hc.continuousOn
  exact ⟨max B 0,le_max_right _ _,fun X hx a ha =>
    (hB (X,a) ⟨hx,mem_sphere_zero_iff_norm.mpr ha⟩).trans (le_max_left _ _)⟩

theorem displaced_support {s t c e : ℝ} (hk : 1 ≤ k) (hkn : k ≤ n)
    (hx : X.PosDef) (hy : Y.PosDef) (hp : P.PosDef)
    (hL : 0 ≤ L) (he : md k X P - md k Y P ≤ L)
    (hK : 0 ≤ K) (hJ : 0 ≤ J) (h₁ : slot k X P Y ≤ B) (h₂ : slot k X P 1 ≤ B)
    (hs : s ∈ Icc (0:ℝ) 1) (h₃ : s-t ≤ K) (h₄ : c-e ≤ J) :
    slot k X P ((s • X + c • 1) - (t • Y + e • 1)) ≤ L + K*B + J*B := by
  have ha := slot_support hk hkn hx hy hp hL he
  have hb := (mul_le_mul_of_nonneg_left ha hs.1).trans (mul_le_of_le_one_left hL hs.2)
  have hc := (mul_le_mul_of_nonneg_right h₃
    (slot_nn hx.posSemidef hp.posSemidef hy.posSemidef k))
  have hd := (mul_le_mul_of_nonneg_right h₄
    (slot_nn hx.posSemidef hp.posSemidef PosSemidef.one k))
  simp at hb ⊢
  linarith only [hb,hc,hd,mul_le_mul_of_nonneg_left h₁ hK,mul_le_mul_of_nonneg_left h₂ hJ]

end CapillaryLp.EK

