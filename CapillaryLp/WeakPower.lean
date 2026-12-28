import CapillaryLp.SurfaceEstimates
import CapillaryLp.EndpointResult
import CapillaryLp.ReflectedHeight
import CapillaryLp.AFUnique

/-! # The estimates of Section 6 for weakly convex solutions -/
noncomputable section

open Set Metric Filter Topology
open scoped RealInnerProductSpace ContDiff

namespace CapillaryLp

variable {n : ℕ} {R : ℝ} {u v : E n → ℝ} {x y : E n}

variable {S T Ω : Set (E n)} {F G : E n → E n} {f g : E n → ℝ} {θ : ℝ} {k : ℕ}

open MeasureTheory

variable {p : ℝ} {φ s : E n → ℝ} {Γ : Set (E (n+1))} {X : E n → Space n}

open scoped NNReal
variable {α B C : ℝ≥0} {J : Set ℝ} {Q : ℝ → ℝ} {Φ : ℝ → E n → ℝ}
  {q : ℝ} {m i : ℕ}

structure WeakSupport (θ : ℝ) (k : ℕ) (q : ℝ) (φ s : E n → ℝ) : Prop where
  regular : C4 (Real.tan θ) s
  positive : Positive (Real.tan θ) s
  parity : EvenOn (Real.tan θ) s
  convex : ∀ x ∈ disk n (Real.tan θ), ∀ b, 0 ≤ tau s x b b
  prescribed : SphericalEquation θ k q φ s

theorem WeakSupport.solves (h : WeakSupport θ k q φ s) (hθ : Acute θ)
    (hk : 1 ≤ k) (hkn : k < n) (hq : 1 ≤ q) (hφ : Admissible θ k q φ) :
    Solves (Real.tan θ) k q φ (lift s) := by
  have hc : C4 (Real.tan θ) (lift s) := fun _ hx => cd_lift (h.regular _ hx)
  have he (x : E n) (hx : x ∈ disk n (Real.tan θ)) :
      sigma k (lift s) x = support (lift s) x ^ (q-1) * φ x := by
    rw [← sigma_eigen (hc.c3.c2 _ hx) hkn.le]
    simpa only [support_lift] using h.prescribed.equation x hx
  have hp : Positive (Real.tan θ) (lift s) := fun _ hx => mul_pos (w_pos _) (h.positive _ hx)
  have hr := lift_convex hθ h.regular.c3 h.convex h.prescribed.robin
  exact ⟨(rank_equation hθ.tan_pos hk hkn hq hφ.pos (hφ.datum hθ) hc hp hr he).cap,hp,he⟩

theorem WeakSupport.lift_even (h : WeakSupport θ k q φ s) : EvenOn (Real.tan θ) (lift s) := by
  intro x hx
  rw [lift,lift,w_neg,h.parity _ hx]

theorem WeakSupport.strict (h : WeakSupport θ k q φ s) (hθ : Acute θ)
    (hk : 1 ≤ k) (hkn : k < n) (hq : 1 ≤ q) (hφ : Admissible θ k q φ) :
    ∀ x ∈ disk n (Real.tan θ), (tauMat s x).PosDef := by
  intro x hx
  have ht := tauMat_pos (h.solves hθ hk hkn hq hφ).cap hx
  rwa [support_lift] at ht

theorem WeakSupport.smooth_rep (h : WeakSupport θ k q φ s) (hθ : Acute θ)
    (hk : 1 ≤ k) (hkn : k < n) (hq : 1 ≤ q) (_hqk : q < k+1) (hφ : Admissible θ k q φ) :
    ∃ u, Solves (Real.tan θ) k q φ u ∧ EvenOn (Real.tan θ) u ∧ Smooth (Real.tan θ) u ∧
      EqOn (support u) s (disk n (Real.tan θ)) := by
  have h4 : C4 (Real.tan θ) (lift s) := fun _ hx => cd_lift (h.regular _ hx)
  have hs := h.solves hθ hk hkn hq hφ
  obtain ⟨v,hv⟩ := DiskSpace.bundle_c3 (le_rfl : (1:ℝ≥0) ≤ 1) h4.c3 hs.cap.robin h.lift_even
  have hl := DiskSpace.level_of_eq hθ.tan_pos hkn.le hφ.pos hs hv
  obtain ⟨u,hu,he,hu',hh⟩ := hl.solution hθ.tan_pos hk hkn one_pos le_rfl hq
    hφ.smooth hφ.pos (hφ.datum hθ)
  exact ⟨u,hu',he,fun _ _ => hu.contDiffAt,fun x hx =>
    (congrArg (· / w x) ((hh.trans hv) hx)).trans (congrFun (support_lift s) x)⟩

theorem section_6_estimates (hk : 1 ≤ k) (hkn : k < n) (hp : 1 < p) (hpk : p < k+1)
    (hθ : Acute θ) (hφ : Admissible θ k p φ) (m : ℕ) :
    ∃ (δ M : ℝ) (B : ℝ≥0), 0 < δ ∧ 1 < M ∧ 0 < B ∧ ∀ q ∈ Icc 1 p, ∀ s,
      WeakSupport θ k q (psi k p φ q) s →
      Between (Real.tan θ) δ M s ∧ (∀ x ∈ disk n (Real.tan θ), (tauMat s x).PosDef) ∧
      ContDiffOn ℝ ∞ s (disk n (Real.tan θ)) ∧
      ∀ α : ℝ≥0, α ≤ 1 → DerivativeBounds (Real.tan θ) α B m s := by
  have h := psi_path hφ.smooth hφ.pos k p
  obtain ⟨l,H,hl,hH,hb⟩ := h.bounds
  obtain ⟨δ,M,hδ,hM,h₀⟩ := Wide.theorem_3_11_reflection hθ hk hkn.le hpk hl hH
  obtain ⟨B,hB,h₁⟩ := h.every hθ.tan_pos hk hkn hpk m
  refine ⟨δ*Real.cos θ,M,B,mul_pos hδ hθ.cos_pos,hM,hB,fun q hq s hs => ?_⟩
  have ha := hφ.power hk hp.le hq.1
  obtain ⟨u,hu,he,hd,heq⟩ := hs.smooth_rep hθ hk hkn hq.1 (hq.2.trans_lt hpk) ha
  let Ψ := psi k p φ q ∘ coordinates (Real.tan θ)
  have hc : EqOn (psi k p φ q) (Wide.pull θ Ψ) (disk n (Real.tan θ)) := by
    intro x _
    simp [Wide.pull,Ψ]
  have hΨ : Wide.BoundedOnCap θ l H Ψ := by
    intro y hy
    obtain ⟨x,hx,rfl⟩ := (Wide.zeta_bijective n hθ).surjOn hy
    change l ≤ Wide.pull θ Ψ x ∧ Wide.pull θ Ψ x ≤ H
    rw [← hc hx]
    exact hb q hq x hx
  have hn : 0 < n := by omega
  have hΓ := (Wide.onCap_iff hθ hc).mpr (hu.surface_solution hθ hn hkn.le hd he)
  obtain ⟨K,ν,hν⟩ := hΓ.prescribed hθ hn hkn.le
  obtain ⟨_,_,_,ht⟩ := h₀ _ K ν Ψ q hν hΓ.1 hΨ hq
  have hs' := hu.cap.supports.unique (Wide.support_pull hν.surface hθ)
  refine ⟨fun x hx => ?_,hs.strict hθ hk hkn hq.1 ha,?_,
    fun α ha => (h₁ q hq u hu he hd α ha).congr heq⟩
  · rw [← heq hx,hs' hx]
    exact ht _ ((Wide.zeta_bijective n hθ).mapsTo hx)
  exact (show ContDiffOn ℝ ∞ (support u) (disk n (Real.tan θ)) from
    fun _ hx => (smooth_support hd _ hx).contDiffWithinAt).congr heq.symm

end CapillaryLp

