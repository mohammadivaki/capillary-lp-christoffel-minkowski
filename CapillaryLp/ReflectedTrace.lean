import CapillaryLp.ReflectedOperator

/-! # The right-hand side of the reflected equation -/
noncomputable section

open Set Metric Filter Topology TauCeti
open scoped NNReal RealInnerProductSpace ContDiff

namespace CapillaryLp.DiskSpace

variable {n : ℕ} {R : ℝ} {α β : ℝ≥0} {x y : E n}

open Matrix
open scoped Matrix.Norms.Elementwise

variable {A : E n → DualMat n} {u : E n → ℝ}

theorem matOf_J (n : ℕ) (R : ℝ) : matOf n (J n R) = (2/R^2) • (1 : Mat n) := by
  ext i j
  change J n R (e i) (e j) = _
  rw [J_apply]
  by_cases h : i = j <;> simp [e,h,Ne.symm]

theorem matOf_Hess (u : E n → ℝ) (x : E n) : matOf n (D2 u x) = Hess u x := by
  ext i j
  rw [Hess_apply]
  rfl

theorem Hess_kelvin (hR : 0 < R) (hu : C2 R u) (hr : Robin R u) (hx : x ∈ outer n R) :
    Hess (kelvin R u) x = (q R x)⁻¹ • conjugate (mirror x) (Hess u (invPt R x)) +
      height u (invPt R x) • ((2/R^2) • (1 : Mat n)) := by
  have h := of_c2 hu hr
  rw [← matOf_Hess,h.d2_kelvin hR,glue_out (h.bOut_rim hR) hx,bOut,map_add,map_smul,
    map_smul,matOf_J]
  have hc := hu _ (invPt_mem hR hx)
  congr 2
  ext i j
  rw [conjugate_apply,mat_congr_entry,form_Hess hc,(hc.isSymmSndFDerivAt (by simp)).eq]
  rfl

def sourceOut (R : ℝ) (A : E n → DualMat n) (u f : E n → ℝ) (x : E n) :=
  (q R x)⁻¹ * f (invPt R x) +
    A (invPt R x) ((2/R^2) • (1 : Mat n)) * height u (invPt R x)

theorem PrincipalPart.trace_out (h : PrincipalPart R α A) (hR : 0 < R) (hu : C2 R u)
    (hr : Robin R u) (hx : x ∈ outer n R) :
    extendA R A x (Hess (kelvin R u) x) = sourceOut R A u (fun y => A y (Hess u y)) x := by
  have hn := outer_ne hR hx
  rw [h.extendA_out hR hx,aOut,ContinuousLinearMap.comp_apply,Hess_kelvin hR hu hr hx,
    map_add,map_smul,mirror_twice hn,map_smul,map_smul,mirror_one hn,map_add,map_smul,map_smul,
    map_smul,sourceOut,map_smul]
  simp only [smul_eq_mul]
  ring

theorem PrincipalPart.trace_jet (h : PrincipalPart R α A) (hR : 0 < R) (v : Solution n R α)
    (hx : x ∈ outer n R) :
    extendA R A x (Hess (lift v) x) =
      sourceOut R A (lift v) (fun y => A y (Hess (lift v) y)) x := by
  have he : kelvin R (lift v) = lift v := by
    funext y
    rcases le_total ‖y‖ R with hy|hy
    · exact kelvin_in (mem_disk.mpr hy)
    · rw [kelvin_out hR hy,vOut,lift_in v (invPt_mem hR hy)]
      exact (kelvin_out hR (u:=raw (value v)) hy).symm
  simpa only [he] using h.trace_out hR (lift_c2 hR v) (lift_robin hR v) hx

theorem lift_bound_outer (hR : 0 < R) (v : Solution n R α)
    (hv : ∀ y ∈ disk n R, |lift v y| ≤ 1) (hx : x ∈ disk n (2*R)) : |lift v x| ≤ 4 := by
  rcases le_total ‖x‖ R with h|h
  · exact (hv _ (mem_disk.mpr h)).trans (by norm_num)
  have he : lift v x = q R x * lift v (invPt R x) := by
    rw [lift_in v (invPt_mem hR h)]
    exact kelvin_out hR h
  have hq : q R x ≤ 4 := by
    rw [q,div_le_iff₀ (by positivity)]
    nlinarith [mem_disk.mp hx,norm_nonneg x]
  rw [he,abs_mul,abs_of_nonneg (le_trans zero_le_one (q_ge hR h))]
  simpa using mul_le_mul hq (hv _ (invPt_mem hR h)) (abs_nonneg _) (by norm_num)

end CapillaryLp.DiskSpace

