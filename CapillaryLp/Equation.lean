import CapillaryLp.Disk
import CapillaryLp.Uniqueness

/-! # The prescribed curvature equation in the chart x ↦ (x,1)/w(x) -/
noncomputable section

open Set Metric Filter Topology
open scoped RealInnerProductSpace ContDiff

namespace CapillaryLp

variable {n : ℕ} {R : ℝ} {u v : E n → ℝ} {x y : E n}

variable {a p : ℝ} {k : ℕ} {φ : E n → ℝ}

/-- The support as a function of the normal, expressed in the chart. -/
def support (u : E n → ℝ) (x : E n) := u x / w x

def lift (s : E n → ℝ) (x : E n) := w x * s x

@[simp] theorem lift_support (u : E n → ℝ) : lift (support u) = u := by
  funext x
  exact mul_div_cancel₀ _ (w_pos x).ne'

@[simp] theorem support_lift (s : E n → ℝ) : support (lift s) = s := by
  funext x
  exact mul_div_cancel_left₀ _ (w_pos x).ne'

theorem support_pos (hp : Positive R u) : Positive R (support u) :=
  fun _ hx => div_pos (hp _ hx) (w_pos _)

theorem support_cont (hu : C2 R u) : ContinuousOn (support u) (disk n R) :=
  hu.cont.div w_smooth.continuous.continuousOn (fun _ _ => (w_pos _).ne')

theorem sigma_cont (hu : C2 R u) (k : ℕ) : ContinuousOn (sigma k u) (disk n R) :=
  (continuousOn_const.mul (area_cont hu k)).div
    (continuous_id.matrix_det.comp_continuousOn (w_reg n R).Hess_cont)
    (fun _ _ => (Hess_w_pos _).det_pos.ne')

@[simp] theorem sigma_model (k : ℕ) (R : ℝ) (x : E n) :
    sigma k (model R) x = (n.choose k : ℝ) := by
  rw [sigma,area,mixedHess,Hess_model,md_self,mul_div_cancel_right₀ _ (Hess_w_pos x).det_pos.ne']

theorem sigma_smul (hu : C2 R u) (hx : x ∈ disk n R) (hk : k ≤ n) (t : ℝ) :
    sigma k (t • u) x = t^k * sigma k u x := by
  unfold sigma area mixedHess
  rw [Hess_smul (hu _ hx),md_smul _ hk]
  ring

/-- The factor on the right of the mixed Hessian equation for a = p − 1. -/
def weight (k : ℕ) (a : ℝ) (φ : E n → ℝ) (x : E n) :=
  (Hess w x).det * φ x / ((n.choose k : ℝ) * w x ^ a)

theorem equation_iff (hk : k ≤ n) (hu : 0 < u x) :
    sigma k u x = support u x ^ a * φ x ↔ area k u x / u x ^ a = weight k a φ x := by
  have hc : 0 < (n.choose k : ℝ) := by exact_mod_cast Nat.choose_pos hk
  have hd := (Hess_w_pos x).det_pos
  have hw := w_pos x
  rw [sigma,support,Real.div_rpow hu.le hw.le,weight]
  field_simp

/-- The equation, strict convexity and the capillary boundary condition.
The datum φ is pulled back from the translated spherical cap. -/
structure Solves (R : ℝ) (k : ℕ) (p : ℝ) (φ u : E n → ℝ) : Prop where
  cap : Cap R u
  pos : Positive R u
  eqn : ∀ x ∈ disk n R, sigma k u x = support u x ^ (p-1) * φ x

theorem solves_of_interior (hn : 0 < n) (hR : 0 < R) (hu : Cap R u) (he : EvenOn R u)
    (hc : ContinuousOn φ (disk n R))
    (h : ∀ x ∈ ball (0 : E n) R, sigma k u x = support u x ^ (p-1) * φ x) :
    Solves R k p φ u := by
  have hp : Positive R u := fun _ hx => hu.support_pos hn hR he hx
  refine ⟨hu,hp,fun _ hx => disk_eq_of_ball_eq (g := fun x => support u x ^ (p-1) * φ x) hR (sigma_cont hu.reg k) ?_ ?_ hx⟩
  · exact ((support_cont hu.reg).rpow_const (p := p-1)
      (fun x hx => Or.inl (support_pos hp x hx).ne')).mul hc
  · exact fun _ hx => h _ hx

theorem Solves.density (hu : Solves R k p φ u) (hk : k ≤ n) (hx : x ∈ disk n R) :
    area k u x / u x ^ (p-1) = weight k (p-1) φ x :=
  (equation_iff hk (hu.pos _ hx)).mp (hu.eqn x hx)

theorem Solves.unique (hu : Solves R k p φ u) (hv : Solves R k p φ v)
    (hn : 0 < n) (hR : 0 < R) (hk : k ≤ n) (hp : 1 < p) (hpk : p < k+1) :
    EqOn u v (disk n R) :=
  unique_area (a := p-1) hn hR hu.cap hv.cap hu.pos hv.pos (by linarith) (by linarith) hk
    (fun _ hx => (hu.density hk hx).trans (hv.density hk hx).symm)

theorem Solves.unique_surface (hu : Solves R k p φ u) (hv : Solves R k p φ v)
    (hn : 0 < n) (hR : 0 < R) (hk : k ≤ n) (hp : 1 < p) (hpk : p < k+1) :
    surface R u = surface R v ∧ body R u = body R v ∧ EqOn (support u) (support v) (disk n R) := by
  have h := hu.unique hv hn hR hk hp hpk
  exact ⟨disk_surface_eq hR hu.cap.reg hv.cap.reg h,disk_body_eq h,
    fun _ hx => by rw [support,support,h hx]⟩

/-- The datum for the unit model. -/
def roundData (R : ℝ) (k : ℕ) (p : ℝ) (x : E n) :=
  (n.choose k : ℝ) / support (model R) x ^ (p-1)

theorem model_solves (n k : ℕ) (p : ℝ) (hR : 0 < R) :
    Solves R k p (roundData (n := n) R k p) (model R) := by
  refine ⟨model_cap n R,model_positive n hR,fun x hx => ?_⟩
  have h := support_pos (model_positive n hR) x hx
  rw [sigma_model,roundData,mul_div_cancel₀ _ (Real.rpow_pos_of_pos h _).ne']


end CapillaryLp

