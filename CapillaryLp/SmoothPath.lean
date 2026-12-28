import CapillaryLp.AllOrders

/-! # The uniform estimates for smooth paths of prescribed densities -/
noncomputable section

open Set Metric Filter Topology
open scoped RealInnerProductSpace ContDiff

namespace CapillaryLp

variable {n : ℕ} {R : ℝ} {u v : E n → ℝ} {x y : E n}

open Matrix
open scoped Matrix.Norms.Elementwise


variable {k : ℕ} {p t δ M : ℝ} {S : Set ℝ} {Q : ℝ → ℝ} {Φ : ℝ → E n → ℝ}

open DiskSpace
open scoped NNReal

variable {ι : Type} {T : ι → ℝ} {U : ι → E n → ℝ} {d : Orders n} {α : ℝ≥0}

theorem Smooth.hessian (hu : Smooth R u) : Smooth R (Hess u) :=
  fun x hx => (matOf n).contDiff.contDiffAt.comp x (smooth_d (smooth_d hu) _ hx)

theorem Smooth.area (hu : Smooth R u) (k : ℕ) : Smooth R (area k u) :=
  fun _ hx => md_cd (hu.hessian _ hx)
    ((show Smooth R (w (n:=n)) from fun _ _ => w_smooth.contDiffAt).hessian _ hx) k

structure SmoothPath (R p : ℝ) (S : Set ℝ) (Q : ℝ → ℝ) (Φ : ℝ → E n → ℝ)
    : Prop extends DataPath R p S Q Φ where
  power : ∀ t ∈ S, ContDiffAt ℝ ∞ Q t
  prescribed : ∀ t ∈ S, ∀ x ∈ disk n R, ContDiffAt ℝ ∞ (Function.uncurry Φ) (t,x)

theorem SmoothPath.rhs_smooth (h : SmoothPath R p S Q Φ) (hk : k ≤ n)
    (ht : t ∈ S) (hx : x ∈ disk n R) {r : ℝ} (hr : 0 < r) :
    ContDiffAt ℝ ∞ (pathRhs k Q Φ) (t,x,r) := by
  let z := (t,x,r)
  have he : ContDiffAt ℝ ∞ (fun p : BasePoint n => Φ p.1 p.2.1) z :=
    (h.prescribed t ht x hx).comp (g:=Function.uncurry Φ) z
      (contDiffAt_fst.prodMk contDiffAt_snd.fst)
  exact cd_rhs (F:=fun p : BasePoint n => Φ p.1) (Q:=fun p => Q p.1)
    (X:=fun p => p.2.1) (V:=fun p => p.2.2) (p:=z) hk
    contDiffAt_snd.fst contDiffAt_snd.snd ((h.power t ht).comp z contDiffAt_fst) he hr

theorem SmoothPath.rhs_bound_all (h : SmoothPath R p S Q Φ) (hkn : k ≤ n)
    (ht : ∀ i, T i ∈ S) (hu : ∀ i, Solves R k (Q (T i)) (Φ (T i)) (U i))
    (hδ : 0 < δ) (hb : ∀ i, Between R δ M (U i))
    (hf : Bounded R α d U) : Bounded R α d (fun i => area k (U i)) := by
  obtain ⟨B,hB⟩ := h.compact.exists_bound_of_continuousOn (continuousOn_id (α:=ℝ))
  have hs := Bounded.constant (f:=T) (n:=n) (M:=B.toNNReal) hf.range
    (fun i => (hB _ (ht i)).trans (Real.le_coe_toNNReal _)) d
  have hc := hs.prod ((Bounded.position hf.range d).prod hf)
  have hg := hc.map_compact (g:=pathRhs k Q Φ)
    (h.compact.prod ((disk_compact n R).prod (isCompact_Icc (a:=δ) (b:=M))))
    (fun i x hx => ⟨ht i,hx,hb i x hx⟩)
    (fun _ hz => h.rhs_smooth hkn hz.1 hz.2.1 (hδ.trans_le hz.2.2.1))
  exact hg.congr (fun i => (hf.smooth i).area k) fun i _ hx => ((hu i).area_eq hkn hx).symm

theorem SmoothPath.high (h : SmoothPath R p S Q Φ) (hR : 0 < R)
    (hk : 1 ≤ k) (hkn : k < n) (hp : p < k+1)
    (ht : ∀ i, T i ∈ S) (hu : ∀ i, Solves R k (Q (T i)) (Φ (T i)) (U i))
    (he : ∀ i, EvenOn R (U i)) (hs : ∀ i, Smooth R (U i)) :
    ∃ α, HighInput R k α U := by
  obtain ⟨δ,D,hδ,hb⟩ := h.jet_bounds hR hk hkn.le hp
  obtain ⟨b,_,hpos,ha⟩ := h.area_bounds hkn.le hδ D
  obtain ⟨α,C,hα,hl,hc⟩ := h.holder hR hk hkn hp
  have hr (i : ι) : C4 R (U i) := fun _ hx => (hs i _ hx).of_le (by simp)
  have hj (i : ι) := hb _ (ht i) _ (hu i) (he i) (hr i)
  have hv (i : ι) := (hj i).2
  have hd (i : ι) := (hu i).cap.reg
  exact ⟨α,⟨hR,hα,hl⟩,hk,hkn,fun i => (hu i).cap,hs,
    ⟨_,D,fun i => ⟨(hv i).val_holder (hd i) hl.le,(hv i).val⟩⟩,
    ⟨_,D,fun i => ⟨(hv i).first_holder (hd i) hl.le,(hv i).first⟩⟩,
    ⟨C,D,fun i => ⟨hc _ (ht i) _ (hu i) (he i) (hr i),(hv i).second⟩⟩,
    ⟨b,hpos,fun i => (ha _ (ht i) _ (hu i) (hj i).1 (hv i)).1⟩,
    fun _ => h.rhs_bound_all hkn.le ht hu hδ (fun i => (hj i).1)⟩


end CapillaryLp

