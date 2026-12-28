import CapillaryLp.Glue

/-! # A twice continuously differentiable extension across the Robin boundary -/
noncomputable section

open Set Metric Filter Topology TauCeti
open scoped NNReal RealInnerProductSpace ContDiff

namespace CapillaryLp.DiskSpace

variable {n : ℕ} {R : ℝ} {α β : ℝ≥0} {x y : E n}

def kelvin (R : ℝ) (u : E n → ℝ) : E n → ℝ := glue R u (vOut R u)

variable {u : E n → ℝ} {G : E n → Form n} {B : E n → Bil n}

theorem kelvin_in : EqOn (kelvin R u) u (disk n R) := glue_in
theorem kelvin_out (hR : 0 < R) : EqOn (kelvin R u) (vOut R u) (outer n R) :=
  glue_out (vOut_rim u hR)

theorem JetOn.d_kelvin (h : JetOn R u G B) (hR : 0 < R) :
    fderiv ℝ (kelvin R u) = glue R G (gOut R u G) :=
  funext fun x => (glue_deriv h.first (fun _ hx => h.first_out hR hx)
    (vOut_rim u hR) (h.gOut_rim hR) x).fderiv

theorem JetOn.d2_kelvin (h : JetOn R u G B) (hR : 0 < R) :
    D2 (kelvin R u) = glue R B (bOut R u G B) := by
  unfold D2
  rw [h.d_kelvin hR]
  exact funext fun x => (glue_deriv h.second (fun _ hx => h.second_out hR hx)
    (h.gOut_rim hR) (h.bOut_rim hR) x).fderiv

theorem JetOn.kelvin_cd (h : JetOn R u G B) (hR : 0 < R) : ContDiff ℝ 2 (kelvin R u) := by
  apply (contDiff_succ_iff_hasFDerivAt (n:=1)).mpr
  refine ⟨glue R G (gOut R u G),?_,glue_deriv h.first (fun _ hx => h.first_out hR hx)
    (vOut_rim u hR) (h.gOut_rim hR)⟩
  apply (contDiff_succ_iff_hasFDerivAt (n:=0)).mpr
  exact ⟨glue R B (bOut R u G B),contDiff_zero.mpr
    (glue_cont h.cont (h.cont_out hR) (h.bOut_rim hR)),
    glue_deriv h.second (fun _ hx => h.second_out hR hx) (h.gOut_rim hR) (h.bOut_rim hR)⟩

theorem kelvin_add (R : ℝ) (u v : E n → ℝ) : kelvin R (u + v) = kelvin R u + kelvin R v := by
  funext x
  by_cases hx : ‖x‖ ≤ R <;> simp [kelvin,glue,vOut,hx,mul_add]

theorem kelvin_smul (R t : ℝ) (u : E n → ℝ) : kelvin R (t • u) = t • kelvin R u := by
  funext x
  by_cases hx : ‖x‖ ≤ R <;> simp [kelvin,glue,vOut,hx,mul_left_comm]

def lift : Solution n R α →ₗ[ℝ] (E n → ℝ) where
  toFun v := kelvin R (raw (value v))
  map_add' v w := by simp [raw_add,kelvin_add]
  map_smul' t v := by simp [raw_smul,kelvin_smul]

theorem lift_cd (hR : 0 < R) (v : Solution n R α) : ContDiff ℝ 2 (lift v) :=
  (solution_jet v).kelvin_cd hR

theorem lift_c2 (hR : 0 < R) (v : Solution n R α) : C2 R (lift v) :=
  fun _ _ => (lift_cd hR v).contDiffAt

theorem lift_in (v : Solution n R α) : EqOn (lift v) (raw (value v)) (disk n R) := kelvin_in

theorem first_in (hR : 0 < R) (v : Solution n R α) :
    EqOn (fderiv ℝ (lift v)) (raw (grad v)) (disk n R) := by
  change EqOn (fderiv ℝ (kelvin R _)) _ _
  rw [(solution_jet v).d_kelvin hR]
  exact glue_in

theorem second_in (hR : 0 < R) (v : Solution n R α) :
    EqOn (D2 (lift v)) (raw (hess v)) (disk n R) := by
  change EqOn (D2 (kelvin R _)) _ _
  rw [(solution_jet v).d2_kelvin hR]
  exact glue_in

theorem lift_even (v : Solution n R α) : EvenOn R (lift v) := by
  intro x hx
  rw [lift_in v (show -x ∈ disk n R by simpa using hx),lift_in v hx]
  exact (jet v).even x hx

theorem lift_robin (hR : 0 < R) (v : Solution n R α) : Robin R (lift v) := by
  intro x hx
  rw [lift_in v (mem_disk.mpr hx.le),first_in hR v (mem_disk.mpr hx.le)]
  exact (jet v).robin x hx

theorem jet_at (hR : 0 < R) (v : Solution n R α) (p : disk n R) :
    v.val p = (lift v p, fderiv ℝ (lift v) p, D2 (lift v) p) := by
  rw [lift_in v p.2,first_in hR v p.2,second_in hR v p.2,raw_coe,raw_coe,raw_coe]
  rfl

theorem solution_ext (hR : 0 < R) {v w : Solution n R α}
    (h : EqOn (lift v) (lift w) (disk n R)) : v = w := by
  have hd : EqOn (fderiv ℝ (lift v)) (fderiv ℝ (lift w)) (disk n R) :=
    fun _ hx => disk_deriv_eq hR hx ((lift_c2 hR v).diff hx) ((lift_c2 hR w).diff hx) h
  have hb : EqOn (D2 (lift v)) (D2 (lift w)) (disk n R) :=
    fun _ hx => disk_deriv_eq hR hx ((lift_c2 hR v).diffD hx) ((lift_c2 hR w).diffD hx) hd
  refine Subtype.ext (HolderSpace.ext fun p => ?_)
  rw [jet_at hR,jet_at hR,h p.2,hd p.2,hb p.2]

end CapillaryLp.DiskSpace

