import CapillaryLp.Angular

/-! # The right side under rotations of the ball -/
noncomputable section

open Set Metric Filter Topology TauCeti
open scoped NNReal RealInnerProductSpace ContDiff

namespace CapillaryLp.DiskSpace

variable {n : ℕ} {R : ℝ} {α β : ℝ≥0} {x y : E n}

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] {m : ℕ} {s : Set (E n)}
  {U : X → Solution n R α} {O : X → End n} {u : E n → ℝ}

variable {k : ℕ} {a : ℝ} {g : E n → ℝ} {v : Solution n R α}

theorem Mixed.weaken (j : ℕ) {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {F : X → E n → Y} {d : ℕ} (h : Mixed s m d F) (hj : j ≤ m) : Mixed s j d F := by
  induction d generalizing F with
  | zero => exact ⟨h.seed.1,h.spatial.of_le (by exact_mod_cast hj)⟩
  | succ d ih => exact ⟨(ih h.lower).seed,fun v => ih (h.diff v)⟩

theorem mixed_motion (h : Motion O) (m : ℕ) (s : Set (E n)) :
    AllMixed s m (fun t x => O t x) :=
  fun _ => Mixed.eval_family (L:=fun x => ContinuousLinearMap.apply ℝ (E n) x) h.smooth
    fun T => T.contDiff.contDiffOn

theorem mixed_data (hR : 0 < R) (hs : s ⊆ disk n R) (m : ℕ)
    (h : Motion O) (hg : ContDiffOn ℝ ∞ g (disk n R)) :
    AllMixed s m (fun t x => g (O t x)) := by
  obtain ⟨f,hf,he⟩ := extend_disk hR hg
  refine ((mixed_motion h m s).map (g:=f) (fun _ _ => hf.contDiffAt)).congr ?_
  exact fun _ hx => h.orthogonal.mono fun _ ht => (he (ht.mem (hs hx))).symm

theorem mixed_area (hR : 0 < R) (hs : s ⊆ disk n R)
    (h : Level k a g v) (hg : ContDiffOn ℝ ∞ g (disk n R))
    (hf : OrbitFamily (lift v) O U) (hi : Gradients s m R α (lift v)) :
    AllMixed s m (fun t x => area k (lift (U t)) x) := by
  have hc : AllMixed s m (fun t x => lift (U t) x) :=
    fun d => Mixed.weaken m (mixed_value hR hs hf.regular (hi hf) d) (by omega)
  have hp (x : E n) (hx : x ∈ s) : 0 < lift (U 0) x := (h.pos _ (hs hx)).trans_eq (hf.center (hs hx)).symm
  have hh := hc.map (g:=fun t => t ^ a) (fun x hx =>
    contDiffAt_id.rpow contDiffAt_const (hp x hx).ne')
  refine ((mixed_data hR hs m hf.toMotion hg).mul hh).congr ?_
  intro x hx
  filter_upwards [hf.value,hf.orthogonal] with t ht ht'
  exact (h.rotate hR ht' ht).eq _ (hs hx)

end CapillaryLp.DiskSpace

