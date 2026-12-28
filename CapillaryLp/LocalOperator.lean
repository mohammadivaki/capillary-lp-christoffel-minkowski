import CapillaryLp.LocalDisk

/-! # The prescribed density in the interior ball -/
noncomputable section

open Set Metric Filter Topology TauCeti
open scoped NNReal RealInnerProductSpace ContDiff

namespace CapillaryLp.DiskSpace.Interior

variable {n : ℕ} {R r : ℝ} {α β : ℝ≥0} {x y : E n}

open Matrix
open scoped Matrix.Norms.Elementwise

variable {k : ℕ} {a : ℝ} {u f g : E n → ℝ} {v : Solution n R α} {z : LocalH n r β (Record n)}

def fields (g u : E n → ℝ) (x : E n) : Record n := ((g x,D2 w x),u x,D2 u x)

def equation (k : ℕ) (a : ℝ) (d : Record n) :=
  d.2.1 ^ (-a) * md k (matOf n d.2.2) (matOf n d.1.2) - d.1.1

def coefficients (u : E n → ℝ) (x : E n) : CoeffData n :=
  (u x,Hess u x,Hess w x)

theorem equation_level (h : Level k a g v) (hx : x ∈ disk n R) :
    equation k a (fields g (lift v) x) = 0 := by
  change lift v x ^ (-a) * area k (lift v) x - g x = 0
  have hp := h.pos _ hx
  rw [h.eq _ hx,Real.rpow_neg hp.le]
  have := Real.rpow_pos_of_pos hp a
  field_simp
  ring

theorem equation_cd (k : ℕ) (a : ℝ) {d : Record n} (hp : 0 < d.2.1) :
    ContDiffAt ℝ ∞ (equation k a) d :=
  ((contDiffAt_snd.fst.rpow contDiffAt_const hp.ne').mul
    (md_cd ((matOf n).contDiff.contDiffAt.comp d contDiffAt_snd.snd)
      ((matOf n).contDiff.contDiffAt.comp d contDiffAt_fst.snd) k)).sub contDiffAt_fst.fst

theorem equation_smooth (k : ℕ) (a : ℝ) (hp : Positive R u)
    (hc : ContinuousOn (fields g u) (disk n R))
    (h : ∀ p : subball n r, z p ∈ fields g u '' disk n R) :
    ContDiffAt ℝ ∞ (post (α:=β) (X:=subball n r) (equation k a)) z ∧
      ∀ᶠ z' in 𝓝 z, ∀ p, post (equation k a) z' p = equation k a (z' p) := by
  apply post_on ((disk_compact n R).image_of_continuousOn hc) h
  rintro _ ⟨x,hx,rfl⟩
  have hh : 0 < (fields g u x).2.1 := hp x hx
  exact (continuous_snd.fst.continuousAt.eventually (lt_mem_nhds hh)).mono
    fun _ hd => equation_cd k a hd

theorem equation_deriv (hk : k ≤ n) (hu : 0 < u x) (g v : E n → ℝ) (a : ℝ) :
    HasDerivAt (fun t : ℝ => equation k a (fields g u x + t • ((0,v x,D2 v x) : Record n)))
      (leading k a (coefficients u x) (Hess v x) - orderZero k a (coefficients u x) * v x) 0 := by
  have hf := (affine_deriv (u x) (v x)).rpow_const (p:=-a) (Or.inl (by simpa using hu.ne'))
  have hg := md_hasDeriv hk (affine_deriv (Hess u x) (Hess v x)) (hasDerivAt_const (0:ℝ) (Hess w x))
  have he (t : ℝ) :
      equation k a (fields g u x + t • ((0,v x,D2 v x) : Record n)) =
      (u x + t • v x)^(-a) * md k (Hess u x + t • Hess v x) (Hess w x) - g x := by
    simp [equation,fields,matOf_Hess]
  simp_rw [he]
  refine ((hf.fun_mul hg).sub_const (g x)).congr_deriv ?_
  rw [leading_apply hk]
  simp only [zero_smul,add_zero,map_zero,mul_zero,orderZero,coefficients,Real.rpow_sub_one hu.ne']
  ring

end CapillaryLp.DiskSpace.Interior

