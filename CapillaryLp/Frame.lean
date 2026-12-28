import CapillaryLp.Tangent

/-! # Uniform ellipticity and supporting planes for reflected solutions -/
noncomputable section

open Set Metric Filter Topology TauCeti.PDE TauCeti.PDE.Capillary
open scoped NNReal RealInnerProductSpace ContDiff

namespace CapillaryLp.EK

variable {n N : ℕ} {R r S ρ h l L B M K J δ γ θ : ℝ} {α : ℝ≥0} {x y z a b : E n}
    {u : E n → ℝ} {A : E n → Mat n} {f g : Fin N → E n → ℝ}

open DiskSpace Matrix
open scoped Matrix.Norms.Elementwise

variable {k : ℕ} {X Y P Q : Mat n} {V W : Set (Mat n)}

structure Frame (R : ℝ) (k : ℕ) (δ : ℝ) (D : ℝ≥0) (V W : Set (Mat n)) (u : E n → ℝ) where
  Z : E n → Mat n
  T : E n → Mat n
  s : E n → ℝ
  c : E n → ℝ
  reg : ContDiff ℝ 2 u
  mem : ∀ x ∈ disk n (2*R), Z x ∈ V
  pos : ∀ x ∈ disk n (2*R), (Z x).PosDef
  coeff : ∀ x ∈ disk n (2*R), T x ∈ W
  level : ∀ x ∈ disk n (2*R), δ ≤ md k (Z x) (T x)
  scale : ∀ x ∈ disk n (2*R), s x ∈ Icc (0:ℝ) 1
  offset : ∀ x ∈ disk n (2*R), |c x| ≤ D
  formula : ∀ x ∈ disk n (2*R), Hess u x = s x • Z x + c x • 1
  lT : LipschitzOnWith D T (disk n (2*R))
  ls : LipschitzOnWith D s (disk n (2*R))
  lc : LipschitzOnWith D c (disk n (2*R))
  lm : LipschitzOnWith D (fun x => md k (Z x) (T x)) (disk n (2*R))

variable {D : ℝ≥0}

def Frame.field (F : Frame R k δ D V W u) (x : E n) :=
  principal n (plane k (F.Z x) (F.T x))

theorem Frame.state (F : Frame R k δ D V W u) (hx : x ∈ disk n (2*R)) :
    (F.Z x,F.T x) ∈ states k δ V W :=
  ⟨F.mem _ hx,F.coeff _ hx,(F.pos _ hx).posSemidef,F.level _ hx⟩

theorem Frame.bound (F : Frame R k δ D V W u)
    (hB : ∀ X ∈ V, ∀ a : E n, ‖a‖ = 1 → |form X a a| ≤ B)
    (hx : x ∈ disk n (2*R)) (ha : ‖a‖ = 1) : |D2 u x a a| ≤ B + D := by
  rw [← form_Hess F.reg.contDiffAt,F.formula _ hx,form_add,form_smul,form_smul,form_one,
    real_inner_self_eq_norm_sq,ha,one_pow,mul_one]
  refine (abs_add_le _ _).trans (add_le_add ?_ (F.offset _ hx))
  rw [abs_mul,abs_of_nonneg (F.scale _ hx).1]
  exact (mul_le_of_le_one_left (abs_nonneg _) (F.scale _ hx).2).trans (hB _ (F.mem _ hx) a ha)

theorem lip_sub {G : E n → ℝ} (h : LipschitzOnWith D G (disk n (2*R)))
    (hx : x ∈ disk n (2*R)) (hy : y ∈ disk n (2*R)) : G x - G y ≤ D * dist x y := by
  exact (le_abs_self _).trans (by simpa only [Real.dist_eq] using h.dist_le_mul x hx y hy)

set_option maxHeartbeats 800000 in
theorem Frame.test (F : Frame R k δ D V W u) (hk : 1 ≤ k) (hkn : k ≤ n)
    (hp : ∀ P ∈ W, P.PosDef) (hL : 0 ≤ L)
    (hm : ∀ X ∈ V, ∀ P ∈ W, ∀ Q ∈ W, md k X Q - md k X P ≤ L * dist P Q)
    (hb : ∀ X ∈ V, ∀ P ∈ W, ∀ Y ∈ V ∪ {1}, slot k X P Y ≤ B)
    (hx : x ∈ disk n (2*R)) (hy : y ∈ disk n (2*R)) :
    pairing (F.field x) (Hess u x - Hess u y) ≤ (D + L*D + D*B + D*B) * dist x y := by
  have he : md k (F.Z x) (F.T x) - md k (F.Z y) (F.T x) ≤
      D * dist x y + L * (D * dist x y) := by
    have hg := hm _ (F.mem _ hy) _ (F.coeff _ hx) _ (F.coeff _ hy)
    have hc := hg.trans (mul_le_mul_of_nonneg_left (F.lT.dist_le_mul x hx y hy) hL)
    have hh := lip_sub F.lm hx hy
    linarith only [hc,hh]
  have hs : (Hess u x - Hess u y).IsHermitian :=
    (isHermitian_hessianMatrix F.reg.contDiffAt).sub (isHermitian_hessianMatrix F.reg.contDiffAt)
  rw [Frame.field,pairing,contract,plane_apply _ _ _ hs,F.formula _ hx,F.formula _ hy]
  have hi := hb _ (F.mem _ hx) _ (F.coeff _ hx)
  refine (displaced_support hk hkn (F.pos _ hx) (F.pos _ hy) (hp _ (F.coeff _ hx))
    (by positivity) he (by positivity) (by positivity)
    (hi _ (Or.inl (F.mem _ hy))) (hi _ (Or.inr rfl)) (F.scale _ hx)
    (lip_sub F.ls hx hy) (lip_sub F.lc hx hy)).trans ?_
  exact le_of_eq (by ring)

theorem frame_estimate (hR : 0 < R) (hk : 1 ≤ k) (hkn : k < n) (hδ : 0 < δ)
    (D : ℝ≥0) (hv : IsCompact V) (hw : IsCompact W) (hp : ∀ P ∈ W, P.PosDef) :
    ∃ (α C : ℝ≥0), 0 < α ∧ α < 1 ∧ ∀ u, Frame R k δ D V W u →
      Holds α (D2 u) (disk n (2*R)) → HolderOnWith C α (D2 u) (disk n R) := by
  obtain ⟨l,L,hl,hL,he⟩ := planes_elliptic hk hkn hδ hv hw hp
  obtain ⟨M,hM,hm⟩ := form_bound hv
  obtain ⟨B,hB,hb⟩ := slot_bound hk hkn.le hv hw
  obtain ⟨K,hK,hg⟩ := md_lip k hv hw
  obtain ⟨α,C,hα,ha,hh⟩ := estimate (n:=n) (by omega) hl hL hR
    (show 0 ≤ (D:ℝ) + K*D + D*B + D*B by positivity) (show 0 ≤ M + D by positivity)
  refine ⟨α,C,hα,ha,fun u F hu => hh u F.field ?_ hu⟩
  refine ⟨F.reg,⟨hl,hL,fun x hx => ?_⟩,fun _ _ => plane_symm _ _ _,
    fun _ hx _ hy => F.test hk hkn.le hp hK hg hb hx hy,fun _ hx _ ha => F.bound hm hx ha⟩
  have hc := he _ (F.state hx)
  exact ⟨fun a => by rw [toQuadraticForm'_apply]; exact hc.1 a,fun a b => hc.2 b a⟩

end CapillaryLp.EK

