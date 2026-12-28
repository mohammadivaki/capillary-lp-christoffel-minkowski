import CapillaryLp.Density
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-! # Smooth dependence of the prescribed density and the interior test function -/
noncomputable section

open Set Metric Filter Topology
open scoped RealInnerProductSpace ContDiff

namespace CapillaryLp

variable {n : ℕ} {R : ℝ} {u v : E n → ℝ} {x y : E n}

variable {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] {p : Y}
  {m : WithTop ℕ∞} {X Z G : Y → E n} {F : Y → E n → ℝ} {Q V : Y → ℝ} {k : ℕ}

theorem cd_w (hX : ContDiffAt ℝ m X p) : ContDiffAt ℝ m (fun y => w (X y)) p := by
  have ha : ContDiffAt ℝ m w (X p) := by
    unfold w
    exact (contDiffAt_const.add (contDiffAt_id.inner ℝ contDiffAt_id)).sqrt
      (by simp; positivity)
  exact ha.comp p hX

theorem cd_factor (hX : ContDiffAt ℝ m X p) (hZ : ContDiffAt ℝ m Z p) :
    ContDiffAt ℝ m (fun y => factor (X y) (Z y)) p := by
  simp only [factor,tilt_eq]
  exact contDiffAt_const.add ((hX.inner ℝ hZ).neg.div ((cd_w hX).pow 2)
    (pow_ne_zero _ (w_pos _).ne'))

theorem cd_recenter (hX : ContDiffAt ℝ m X p) (hZ : ContDiffAt ℝ m Z p)
    (h : factor (X p) (Z p) ≠ 0) : ContDiffAt ℝ m (fun y => recenter (X y) (Z y)) p :=
  hX.add (((cd_factor hX hZ).inv h).smul hZ)

theorem cd_rhs (hk : k ≤ n) (hX : ContDiffAt ℝ m X p) (hV : ContDiffAt ℝ m V p)
    (hQ : ContDiffAt ℝ m Q p) (hF : ContDiffAt ℝ m (fun y => F y (X y)) p)
    (hp : 0 < V p) : ContDiffAt ℝ m (fun y => rhs k (Q y) (F y) (X y) (V y)) p := by
  have hh : 0 < (n.choose k:ℝ) := by exact_mod_cast Nat.choose_pos hk
  have hw := w_pos (X p)
  have hc := (hV.div (cd_w hX) hw.ne').rpow (hQ.sub (contDiffAt_const (c := (1:ℝ)))) (div_pos hp hw).ne'
  exact (hc.mul hF).div (contDiffAt_const.mul ((cd_w hX).pow (n+2))) (by positivity)

theorem cd_testDensity (hk : k ≤ n) (hX : ContDiffAt ℝ 2 X p) (hZ : ContDiffAt ℝ 2 Z p)
    (hG : ContDiffAt ℝ 2 G p) (hV : ContDiffAt ℝ 2 V p) (hQ : ContDiffAt ℝ 2 Q p)
    (hF : ContDiffAt ℝ 2 (Function.uncurry F) (p,X p)) (hp : 0 < V p)
    (hφ : 0 < F p (X p)) (hz : Z p = 0) :
    ContDiffAt ℝ 2 (fun y => testDensity k (Q y) (F y) (X y) (V y) (G y) (Z y)) p := by
  let L (y : Y) := recenter (X y) (Z y)
  let T (y : Y) := tangentValue (X y) (V y) (G y) (L y)
  have hf : factor (X p) (Z p) = 1 := by simp [hz]
  have hl : L p = X p := by simp [L,hz]
  have ht : T p = V p := by simp [T,hl]
  have hc : ContDiffAt ℝ 2 L p := cd_recenter hX hZ (by rw [hf]; norm_num)
  have hd : ContDiffAt ℝ 2 T p := hV.add (hG.inner ℝ (hc.sub hX))
  have h1 := cd_rhs (F := F) hk hX hV hQ (hF.comp (g := Function.uncurry F) p (contDiffAt_id.prodMk hX)) hp
  have hF' : ContDiffAt ℝ 2 (Function.uncurry F) (p,L p) := by rwa [hl]
  have h2 := cd_rhs (F := F) hk hc hd hQ (hF'.comp (g := Function.uncurry F) p (contDiffAt_id.prodMk hc)) (ht.symm ▸ hp)
  have ha := rhs_pos hk hφ hp (Q p)
  exact ((h2.div ((cd_factor hX hZ).pow (n+2)) (by simp [hf])).div h1 ha.ne').rpow
    contDiffAt_const (by simp [ht,hl,hf,ha.ne'])

end CapillaryLp

