import CapillaryLp.Calculus
import CapillaryLp.Extrema
import Mathlib.Topology.Separation.Hausdorff

/-! # The capillary body in the half-space -/
noncomputable section

open Set Metric Filter Topology
open scoped RealInnerProductSpace ContDiff

namespace CapillaryLp

variable {n : ℕ} {R : ℝ} {u v : E n → ℝ} {x y : E n}

variable {z : Space n}

open scoped Pointwise

@[simp] theorem plane_add (a b : Space n) (x : E n) :
    plane (a+b) x = plane a x + plane b x := by
  simp [plane,inner_add_left]
  ring

@[simp] theorem plane_smul (t : ℝ) (a : Space n) (x : E n) :
    plane (t • a) x = t * plane a x := by
  simp [plane,real_inner_smul_left,mul_add]

theorem body_convex (R : ℝ) (u : E n → ℝ) : Convex ℝ (body R u) := by
  intro a ha b hb s t hs ht h
  refine ⟨add_nonneg (mul_nonneg hs ha.1) (mul_nonneg ht hb.1),fun x hx => ?_⟩
  rw [plane_add,plane_smul,plane_smul]
  exact (add_le_add (mul_le_mul_of_nonneg_left (ha.2 _ hx) hs)
    (mul_le_mul_of_nonneg_left (hb.2 _ hx) ht)).trans_eq (by rw [← add_mul, h, one_mul])

theorem body_closed (R : ℝ) (u : E n → ℝ) : IsClosed (body R u) := by
  change IsClosed ({z : Space n | 0 ≤ z.2} ∩ {z | ∀ x ∈ disk n R, plane z x ≤ u x})
  refine (isClosed_le continuous_const continuous_snd).inter ?_
  simp only [ofPred_forall]
  exact isClosed_iInter fun x => isClosed_iInter fun _ =>
    isClosed_le ((continuous_fst.inner continuous_const).add continuous_snd) continuous_const

theorem mem_body_mono (hz : z ∈ body R u) {a : ℝ} (ha : 0 ≤ a) (ha' : a ≤ z.2) :
    (z.1,a) ∈ body R u :=
  ⟨ha,fun x hx => (add_le_add (le_refl ⟪z.1,x⟫) ha').trans (hz.2 x hx)⟩

theorem graph_gradient (hR : 0 < R) (hu : C2 R u) (hr : Robin R u)
    (hx : x ∈ disk n R) (ha : 0 ≤ u x - ⟪z.1,x⟫)
    (hm : ∀ y ∈ disk n R, u x - ⟪z.1,x⟫ ≤ u y - ⟪z.1,y⟫) :
    gradient u x = z.1 := by
  let L : E n →L[ℝ] ℝ := innerSL ℝ z.1
  let f (y : E n) := u y - L y
  have hd : HasFDerivAt f (fderiv ℝ u x - L) x :=
    (hu.diff hx).hasFDerivAt.sub L.hasFDerivAt
  have h := min_stationary hR hd.differentiableAt hx hm (by
    intro he
    rw [hd.fderiv]
    change 0 ≤ fderiv ℝ u x x - ⟪z.1,x⟫
    rw [hr x he]
    exact ha)
  rw [hd.fderiv] at h
  apply ext_inner_right ℝ
  intro y
  rw [inner_gradient_left,sub_eq_zero.mp h]
  rfl

theorem graph_contact (hR : 0 < R) (hu : C2 R u) (hr : Robin R u)
    (hz : z ∈ body R u) (hx : x ∈ disk n R) (he : plane z x = u x) :
    z = point u x := by
  have hm (y) (hy : y ∈ disk n R) : z.2 ≤ u y - ⟪z.1,y⟫ := by
    have := hz.2 y hy
    unfold plane at this
    linarith
  have eq : u x - ⟪z.1,x⟫ = z.2 := by rw [← he,plane]; ring
  have hg := graph_gradient (z := z) hR hu hr hx (hz.1.trans_eq eq.symm)
    (fun y hy => eq.trans_le (hm _ hy))
  apply Prod.ext
  · exact hg.symm
  · change z.2 = u x - fderiv ℝ u x x
    rw [← inner_gradient_left,hg,eq]

theorem graph_cover (hR : 0 < R) (hu : C2 R u) (hr : Robin R u) (hz : z ∈ body R u) :
    ∃ x ∈ disk n R, gradient u x = z.1 ∧ z.2 ≤ height u x := by
  obtain ⟨x,hx,hm⟩ := (disk_compact n R).exists_isMinOn
    ⟨0,zero_mem_disk n hR.le⟩ (hu.cont.sub (continuousOn_const.inner continuousOn_id)
      (g := fun y => ⟪z.1,y⟫))
  have h : z.2 ≤ u x - ⟪z.1,x⟫ := by
    have := hz.2 x hx
    unfold plane at this
    linarith
  have hg := graph_gradient (z := z) hR hu hr hx (hz.1.trans h) (fun _ hy => hm hy)
  refine ⟨x,hx,hg,?_⟩
  rwa [height,← inner_gradient_left,hg]

namespace Cap

theorem body_eq (hu : Cap R u) (hn : 0 < n) (hR : 0 < R) :
    body R u = {z | 0 ≤ z.2 ∧ ∃ x ∈ disk n R, gradient u x = z.1 ∧ z.2 ≤ height u x} := by
  ext z
  constructor
  · intro hz
    exact ⟨hz.1,graph_cover hR hu.reg hu.robin hz⟩
  · rintro ⟨ha,x,hx,hg,hh⟩
    have h := mem_body_mono (hu.point_mem hn hx) ha hh
    simpa only [point,hg,Prod.mk.eta] using h

theorem compact (hu : Cap R u) (hR : 0 < R) : IsCompact (body R u) := by
  apply IsCompact.of_isClosed_subset
    (((disk_compact n R).image_of_continuousOn hu.reg.grad_cont).prod
      (isCompact_Icc (a := 0) (b := u 0))) (body_closed R u)
  intro z hz
  obtain ⟨x,hx,hg,hh⟩ := graph_cover hR hu.reg hu.robin hz
  exact ⟨⟨x,hx,hg⟩,hz.1,hh.trans (hu.height_le hx)⟩

theorem surface_compact (hu : Cap R u) : IsCompact (surface R u) :=
  (disk_compact n R).image_of_continuousOn hu.reg.point_cont

theorem surface_connected (hu : Cap R u) (hR : 0 < R) :
    IsConnected (surface R u) :=
  ((disk_convex n R).isConnected ⟨0,zero_mem_disk n hR.le⟩).image _ hu.reg.point_cont

theorem embedding (hu : Cap R u) : IsEmbedding (fun x : disk n R => point u x) := by
  let : CompactSpace (disk n R) := isCompact_iff_compactSpace.mp (disk_compact n R)
  exact ((continuousOn_iff_continuous_domRestrict.mp hu.reg.point_cont).isClosedEmbedding
    (fun x y h => Subtype.ext (hu.point_inj x.property y.property h))).isEmbedding

theorem top (hu : Cap R u) (hR : 0 < R) :
    IsGreatest (Prod.snd '' surface R u) (u 0) := by
  constructor
  · exact ⟨point u 0,⟨0,zero_mem_disk n hR.le,rfl⟩, height_zero u⟩
  · rintro _ ⟨_,⟨x,hx,rfl⟩,rfl⟩
    exact hu.height_le hx

theorem support (hu : Cap R u) (hn : 0 < n) (hx : x ∈ disk n R) :
    IsGreatest ((fun z => plane z x) '' body R u) (u x) :=
  ⟨⟨point u x,hu.point_mem hn hx,plane_point_self u x⟩, by
    rintro _ ⟨z,hz,rfl⟩
    exact hz.2 x hx⟩

theorem eqOn_of_body_eq (hu : Cap R u) (hv : Cap R v) (hn : 0 < n)
    (he : body R u = body R v) : EqOn u v (disk n R) := by
  intro x hx
  have h := hu.support hn hx
  rw [he] at h
  exact h.unique (hv.support hn hx)

end Cap

end CapillaryLp

