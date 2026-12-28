import CapillaryLp.ReflectedEstimate
import CapillaryLp.Radii

/-! # A uniform Hölder estimate along a compact path of data -/
noncomputable section

open Set Metric Filter Topology
open scoped RealInnerProductSpace ContDiff

namespace CapillaryLp

variable {n : ℕ} {R : ℝ} {u v : E n → ℝ} {x y : E n}

variable {k : ℕ} {p t δ M : ℝ} {S : Set ℝ} {Q : ℝ → ℝ} {Φ : ℝ → E n → ℝ}

open scoped NNReal

theorem DataPath.jet_bounds (h : DataPath R p S Q Φ) (hR : 0 < R)
    (hk : 1 ≤ k) (hkn : k ≤ n) (hp : p < k+1) :
    ∃ (δ : ℝ) (D : ℝ≥0), 0 < δ ∧
      ∀ t ∈ S, ∀ u, Solves R k (Q t) (Φ t) u → EvenOn R u → C4 R u →
        Between R δ D u ∧ DiskSpace.JetBound R D u := by
  obtain ⟨δ,M,hδ,hM,h₁⟩ := h.first hR hk hkn hp
  obtain ⟨B,hB,h₂⟩ := h.radius_bound hR hk hkn hp
  have hm := zero_le_one.trans hM
  have hb := zero_le_one.trans hB
  let D : ℝ≥0 := ⟨max M (max (M/R) B),by positivity⟩
  have hm' : M ≤ D := le_max_left _ _
  have hg' : M/R ≤ D := (le_max_left _ _).trans (le_max_right _ _)
  have hb' : B ≤ D := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨δ,D,hδ,fun t ht u hu he hd => ?_⟩
  obtain ⟨hs,hg⟩ := h₁ _ ht _ hu he
  refine ⟨fun _ hx => ⟨(hs _ hx).1,(hs _ hx).2.trans hm'⟩,?_,?_,?_⟩
  · intro x hx
    rw [Real.norm_of_nonneg (hu.pos _ hx).le]
    exact (hs _ hx).2.trans hm'
  · intro x hx
    have hh := hg _ hx
    simp only [gradient,LinearIsometryEquiv.norm_map] at hh
    exact hh.trans hg'
  · exact fun _ hx => (h₂ _ ht _ hu he hd _ hx).2.1.trans hb'

theorem DataPath.area_bounds (h : DataPath R p S Q Φ) (hkn : k ≤ n)
    (hδ : 0 < δ) (D : ℝ≥0) :
    ∃ (b : ℝ) (C : ℝ≥0), 0 < b ∧
      ∀ t ∈ S, ∀ u, Solves R k (Q t) (Φ t) u → Between R δ D u → DiskSpace.JetBound R D u →
        (∀ x ∈ disk n R, b ≤ area k u x) ∧ LipschitzOnWith C (area k u) (disk n R) := by
  let V : Set (BasePoint n) := S ×ˢ disk n R ×ˢ Icc δ (D:ℝ)
  let G := pathRhs k Q Φ
  have hs : IsCompact V := h.compact.prod ((disk_compact n R).prod isCompact_Icc)
  have hc : ∀ z ∈ V, ContDiffAt ℝ 1 G z :=
    fun z hz => (h.rhs_cd hkn hz.1 hz.2.1 (hδ.trans_le hz.2.2.1)).of_le (by norm_num)
  obtain ⟨C,hC⟩ := DiskSpace.compact_lipschitz hs hc
  obtain ⟨b,hb,hb'⟩ := compact_positive hs hC.continuousOn
    (fun z hz => rhs_pos hkn (h.pos _ hz.1 _ hz.2.1) (hδ.trans_le hz.2.2.1) _)
  refine ⟨b,C * max 1 D,hb,fun t ht u hu hs hj => ?_⟩
  have hv (x : E n) (hx : x ∈ disk n R) : (t,x,u x) ∈ V := ⟨ht,hx,hs _ hx⟩
  have he (x : E n) (hx : x ∈ disk n R) : area k u x = G (t,x,u x) := hu.area_eq hkn hx
  refine ⟨fun x hx => (hb' _ (hv x hx)).trans_eq (he x hx).symm,?_⟩
  refine LipschitzOnWith.of_dist_le_mul fun x hx y hy => ?_
  rw [he x hx,he y hy,NNReal.coe_mul,mul_assoc]
  refine (hC.dist_le_mul _ (hv x hx) _ (hv y hy)).trans
    (mul_le_mul_of_nonneg_left ?_ C.coe_nonneg)
  simp only [Prod.dist_eq,dist_self,NNReal.coe_max,NNReal.coe_one]
  refine max_le (by positivity) (max_le ?_ ?_)
  · exact le_mul_of_one_le_left dist_nonneg (le_max_left _ _)
  · exact ((hj.val_lip hu.cap.reg).dist_le_mul x hx y hy).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) dist_nonneg)

structure PathSolution (R : ℝ) (k : ℕ) (S : Set ℝ) (Q : ℝ → ℝ) (Φ : ℝ → E n → ℝ) where
  t : ℝ
  u : E n → ℝ
  mem : t ∈ S
  sol : Solves R k (Q t) (Φ t) u
  even : EvenOn R u
  reg : C4 R u

theorem DataPath.holder (h : DataPath R p S Q Φ) (hR : 0 < R)
    (hk : 1 ≤ k) (hkn : k < n) (hp : p < k+1) :
    ∃ (α C : ℝ≥0), 0 < α ∧ α < 1 ∧ ∀ t ∈ S, ∀ u,
      Solves R k (Q t) (Φ t) u → EvenOn R u → C4 R u →
        HolderOnWith C α (D2 u) (disk n R) := by
  obtain ⟨δ,D,hδ,hj⟩ := h.jet_bounds hR hk hkn.le hp
  obtain ⟨b,B,hb,he⟩ := h.area_bounds hkn.le hδ D
  let I := PathSolution R k S Q Φ
  have h₁ (i : I) := hj i.t i.mem i.u i.sol i.even i.reg
  have h₂ (i : I) := he i.t i.mem i.u i.sol (h₁ i).1 (h₁ i).2
  obtain ⟨α,C,hα,ha,hc⟩ := EK.uniform_estimate (U:=fun i : I => i.u) hR hk hkn hb
    (fun i => i.sol.cap) (fun i => i.reg.c3) (fun i => (h₁ i).2)
    (fun i => (h₂ i).1) (fun i => (h₂ i).2)
  exact ⟨α,C,hα,ha,fun t ht u hu he hd => hc ⟨t,u,ht,hu,he,hd⟩⟩

end CapillaryLp

