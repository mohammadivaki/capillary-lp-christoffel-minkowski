import CapillaryLp.Path
import CapillaryLp.DataRegular

/-! # The uniform second derivative bound for the interior test function -/
noncomputable section

open Set Metric Filter Topology
open scoped RealInnerProductSpace ContDiff

namespace CapillaryLp

variable {n : ℕ} {R : ℝ} {u v : E n → ℝ} {x y : E n}


variable {k : ℕ} {p t δ M : ℝ} {S : Set ℝ} {Q : ℝ → ℝ} {Φ : ℝ → E n → ℝ}

abbrev TestPoint (n : ℕ) := (ℝ × E n) × ℝ × E n

def pathTest (k : ℕ) (Q : ℝ → ℝ) (Φ : ℝ → E n → ℝ) (z : TestPoint n) :=
  testDensity k (Q z.1.1) (Φ z.1.1) z.1.2 z.2.1 z.2.2

theorem DataPath.test_cd (h : DataPath R p S Q Φ) (hk : k ≤ n)
    (ht : t ∈ S) (hx : x ∈ disk n R) {r : ℝ} (hr : 0 < r) (g : E n) :
    ContDiffAt ℝ 2 (Function.uncurry (pathTest k Q Φ)) (((t,x),r,g),0) := by
  let z : TestPoint n × E n := (((t,x),r,g),0)
  let L (w : TestPoint n × E n) := w.1.1.1
  have hl : ContDiffAt ℝ 2 L z := contDiffAt_fst.fst.fst
  have hf : ContDiffAt ℝ 2 (Function.uncurry fun w => Φ (L w)) (z,x) :=
    (h.data t ht x hx).comp (g := Function.uncurry Φ) (z,x)
      ((hl.comp (z,x) contDiffAt_fst).prodMk contDiffAt_snd)
  exact cd_testDensity (p := z) (X := fun w => w.1.1.2) (Z := Prod.snd)
    (V := fun w => w.1.2.1) (G := fun w => w.1.2.2) (F := fun w => Φ (L w))
    (Q := fun w => Q (L w)) hk contDiffAt_fst.fst.snd contDiffAt_snd contDiffAt_fst.snd.snd
      contDiffAt_fst.snd.fst ((h.exponent t ht).comp z hl) hf hr (h.pos _ ht _ hx) rfl

set_option maxHeartbeats 450000 in
theorem DataPath.test_bound (h : DataPath R p S Q Φ) (hk : k ≤ n) (hδ : 0 < δ) (M B : ℝ) :
    ∃ J : ℝ, 0 ≤ J ∧ ∀ t ∈ S, ∀ x ∈ disk n R, ∀ r ∈ Icc δ M, ∀ g : E n, ‖g‖ ≤ B →
      ContDiffAt ℝ 2 (testDensity k (Q t) (Φ t) x r g) 0 ∧
        ∀ a : E n, ‖a‖ = 1 → -J ≤ D2 (testDensity k (Q t) (Φ t) x r g) 0 a a := by
  let D : Set (TestPoint n) := (S ×ˢ disk n R) ×ˢ Icc δ M ×ˢ disk n B
  have hs : IsCompact D :=
    (h.compact.prod (disk_compact n R)).prod (isCompact_Icc.prod (disk_compact n B))
  have hc : ∀ z ∈ D, ContDiffAt ℝ 2 (Function.uncurry (pathTest k Q Φ)) (z,0) :=
    fun z hz => h.test_cd hk hz.1.1 hz.1.2 (hδ.trans_le hz.2.1.1) z.2.2
  obtain ⟨J,hJ,hb⟩ := family_bound hs hc
  refine ⟨J,hJ,?_⟩
  intro t ht x hx r hr g hg
  have hm : ((t,x),r,g) ∈ D := ⟨⟨ht,hx⟩,hr,mem_disk.mpr hg⟩
  exact ⟨family_slice (F := pathTest k Q Φ) (y₀ := ((t,x),r,g)) (hc ((t,x),r,g) hm),
    hb ((t,x),r,g) hm⟩

end CapillaryLp

