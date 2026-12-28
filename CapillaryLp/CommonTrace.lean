import CapillaryLp.Common

/-! # The right-hand side of the reflected linear equations -/
noncomputable section

open Set Metric Filter Topology TauCeti
open scoped NNReal RealInnerProductSpace ContDiff

namespace CapillaryLp.DiskSpace

variable {n : ℕ} {R : ℝ} {α β : ℝ≥0} {x y : E n}

open Matrix
open scoped Matrix.Norms.Elementwise

variable {ι : Type} {A : ι → E n → DualMat n} {U : ι → E n → ℝ} {M K : ℝ≥0}
variable {V : ι → E n → ℝ}

def principalTrace (A : ι → E n → DualMat n) (V : ι → E n → ℝ) (i : ι) (x : E n) :=
  A i x (Hess (V i) x)

theorem Common.entries (h : Common R α A) (hR : 0 < R) (hα : 0 < α) (ha : α ≤ 1) :
    ∃ B, ∀ i j k, HolderOnWith B α
      (fun x => principal n (extendA R (A i) x) j k) (disk n (2*R)) := by
  obtain ⟨K,hK⟩ := (h.out hR hα ha).holder
  obtain ⟨C,hC⟩ : ∃ C, LipschitzWith C (principal n) := ⟨_,(principal n).lipschitzWith⟩
  refine ⟨C*K,fun i j k => HolderOnWith.of_dist_le fun x hx y hy => ?_⟩
  refine le_trans ?_ ((hC.comp_holderOnWith (hK i)).dist_le hx hy)
  rw [dist_eq_norm,dist_eq_norm]
  exact Matrix.norm_apply_le_norm _ (i:=j) (j:=k)

theorem uniform_height_of_first (hα : 0 < α) (ha : α ≤ 1)
    (hv : Uniform α V (disk n R))
    (hd : Uniform α (fun i => fderiv ℝ (V i)) (disk n R)) :
    Uniform α (fun i => height (V i)) (disk n R) := by
  have hi : Holds α (fun x => x) (disk n R) :=
    holds_c1 ha (disk_compact n R) (fun _ _ => contDiffAt_id)
  exact hv.sub ((hd.prod (hi.uniform hα (disk_compact n R))).post
    (F:=fun p : Form n × E n => p.1 p.2) (contDiff_fst.clm_apply contDiff_snd))

theorem Common.trace (h : Common R α A) (hR : 0 < R) (hα : 0 < α) (ha : α ≤ 1)
    (hc : ∀ i, C2 R (V i)) (hr : ∀ i, Robin R (V i))
    (hv : Uniform α V (disk n R)) (hd : Uniform α (fun i => fderiv ℝ (V i)) (disk n R))
    (ht : Uniform α (principalTrace A V) (disk n R)) :
    Uniform α (fun i x => extendA R (A i) x (Hess (kelvin R (V i)) x)) (disk n (2*R)) := by
  apply Uniform.across _ _ hR
  · apply ht.congr
    intro i x hx
    have hk : C2 R (kelvin R (V i)) := fun _ _ => ((of_c2 (hc i) (hr i)).kelvin_cd hR).contDiffAt
    dsimp only [principalTrace]
    rw [extendA_in hx,disk_Hess_eq hR hk (hc i) kelvin_in hx]
  have hq : Holds α (fun x => (q R x)⁻¹) (annulus n R) :=
    holds_c1 ha (annulus_compact n R) (fun _ hx =>
      (q_cd _ _).contDiffAt.inv (q_pos hR (outer_ne hR hx.2)).ne')
  have hh := (uniform_height_of_first hα ha hv hd).pre_inv hR
  have hb := Uniform.evalL (X:=Mat n) (Y:=ℝ) h.holder ((2/R^2) • (1 : Mat n))
  have he := ((hq.uniform hα (annulus_compact n R)).mul (ht.pre_inv hR)).add
    ((hb.pre_inv hR).mul hh)
  exact he.congr fun i _ hx => ((h.part i).trace_out hR (hc i) (hr i) hx.2).symm

theorem kelvin_bound {v : E n → ℝ} (hR : 0 < R)
    (hv : ∀ y ∈ disk n R, ‖v y‖ ≤ M) (hx : x ∈ disk n (2*R)) :
    |kelvin R v x| ≤ ((4*M:ℝ≥0):ℝ) := by
  rw [NNReal.coe_mul,NNReal.coe_ofNat]
  rcases le_total ‖x‖ R with h|h
  · rw [kelvin_in (mem_disk.mpr h)]
    exact (hv _ (mem_disk.mpr h)).trans (le_mul_of_one_le_left M.coe_nonneg (by norm_num))
  have hq : q R x ≤ 4 := by
    rw [q,div_le_iff₀ (by positivity)]
    nlinarith [mem_disk.mp hx,norm_nonneg x]
  rw [kelvin_out hR h,vOut,abs_mul,abs_of_nonneg (le_trans zero_le_one (q_ge hR h))]
  exact mul_le_mul hq (hv _ (invPt_mem hR h)) (abs_nonneg _) (by norm_num)

end CapillaryLp.DiskSpace

