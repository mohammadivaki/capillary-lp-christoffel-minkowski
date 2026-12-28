import CapillaryLp.LocalBranch
import CapillaryLp.Regularity

/-! # Smooth families of right-hand sides in the even Hölder space -/
noncomputable section

open Set Metric Filter Topology TauCeti
open scoped NNReal RealInnerProductSpace ContDiff

namespace CapillaryLp.DiskSpace

variable {n : ℕ} {R : ℝ} {α β : ℝ≥0} {x y : E n}

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    {F : X → E n → ℝ} {S : Set X} {t : X}

theorem data_family (ha : α ≤ 1) (hf : ∀ t ∈ S, ∀ x ∈ disk n R,
      SmoothNear (Function.uncurry F) (t,x)) (he : ∀ t ∈ S, EvenOn R (F t)) :
    ∃ G : X → Target n R α, (∀ t ∈ S, ContDiffAt ℝ ∞ G t) ∧
      ∀ t ∈ S, ∀ p : disk n R, (G t).val p = F t p := by
  obtain ⟨b,hb⟩ := pack_c1 (R:=R) (n:=n) ha (f:=id) contDiffOn_id
  let T (t : X) : H n R α (X × E n) := HolderSpace.prodMkL (HolderSpace.constL t,b)
  have hc : ContDiff ℝ ∞ T :=
    HolderSpace.prodMkL.contDiff.comp (HolderSpace.constL.contDiff.prodMk contDiff_const)
  have ht (t : X) (p : disk n R) : T t p = (t,p.val) := by simp [T,hb]
  have hg (t : X) (h : t ∈ S) (p : disk n R) : SmoothNear (Function.uncurry F) (T t p) := by
    rw [ht]
    exact hf t h _ p.2
  refine ⟨fun t => project (post (Function.uncurry F) (T t)),fun t h =>
    project.contDiff.contDiffAt.comp t ((post_smooth (hg t h)).1.comp t hc.contDiffAt),?_⟩
  intro t h p
  apply project_eq _ (he t h)
  intro q
  rw [(post_smooth (hg t h)).2.self_of_nhds q,ht]
  rfl

variable {k : ℕ} {a : ℝ} {φ : E n → ℝ} {Q : ℝ → ℝ} {Φ : ℝ → E n → ℝ} {J : Set ℝ}

theorem weight_pos (hk : k ≤ n) (hp : Positive R φ) (a : ℝ) : Positive R (weight k a φ) := by
  intro x hx
  exact div_pos (mul_pos (Hess_w_pos x).det_pos (hp _ hx))
    (mul_pos (by exact_mod_cast Nat.choose_pos hk) (Real.rpow_pos_of_pos (w_pos _) _))

theorem weight_even (he : EvenOn R φ) (k : ℕ) (a : ℝ) : EvenOn R (weight k a φ) := by
  intro x hx
  simp [weight,he _ hx,det_Hess_w]

def pathWeight (k : ℕ) (Q : ℝ → ℝ) (Φ : ℝ → E n → ℝ) (t : ℝ) :=
  weight k (Q t - 1) (Φ t)

theorem weight_near (hk : k ≤ n) (hQ : ContDiff ℝ ∞ Q)
    {t : ℝ} (h : SmoothNear (Function.uncurry Φ) (t,x)) :
    SmoothNear (Function.uncurry (pathWeight k Q Φ)) (t,x) := by
  have he : Function.uncurry (pathWeight k Q Φ) = fun z : ℝ × E n =>
      (w z.2 ^ (n + 2))⁻¹ * Function.uncurry Φ z / ((n.choose k : ℝ) * w z.2 ^ (Q z.1 - 1)) := by
    ext z
    simp [Function.uncurry,pathWeight,weight,det_Hess_w]
  rw [he]
  filter_upwards [h] with z hz
  have hw : ContDiffAt ℝ ∞ (fun z : ℝ × E n => w z.2) z :=
    w_smooth.contDiffAt.comp _ contDiffAt_snd
  have hp := w_pos z.2
  have hn := Nat.choose_pos hk
  exact (((hw.pow _).inv (by positivity)).mul hz).div (contDiffAt_const.mul
    (hw.rpow ((hQ.contDiffAt.comp _ contDiffAt_fst).sub contDiffAt_const) hp.ne')) (by positivity)

end CapillaryLp.DiskSpace

