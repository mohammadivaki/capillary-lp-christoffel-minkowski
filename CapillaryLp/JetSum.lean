import CapillaryLp.Jet

/-! # A second derivative inequality for positive sums of products -/
noncomputable section

open Set Metric Filter Topology
open scoped RealInnerProductSpace ContDiff

namespace CapillaryLp

variable {F G : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]

open Finset
variable {ι : Type*} {k : ℕ}

theorem Jet.poly (a b c : F) : Jet (fun t : ℝ => a + t • b + t^2 • c) b ((2:ℝ) • c) := by
  have he := (Jet.line a b).add ((Jet.id.mul Jet.id).smul (Jet.const c))
  simpa [pow_two,one_add_one_eq_two] using he

def pf (r t : ℝ) := 1 + t * r + t^2 * r^2

theorem pf_jet (r : ℝ) : Jet (pf r) r (2*r^2) := Jet.poly 1 r (r^2)

@[simp] theorem pf_zero (r : ℝ) : pf r 0 = 1 := by simp [pf]

theorem prod_jet (s : Finset ι) (b : ι → ℝ) :
    Jet (fun t => ∏ i ∈ s, pf (b i) t) (∑ i ∈ s, b i)
      ((∑ i ∈ s, b i)^2 + ∑ i ∈ s, b i ^ 2) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using Jet.const (1:ℝ)
  | insert j s hj ih =>
    simp only [prod_insert hj,sum_insert hj]
    have he := (pf_jet (b j)).mul ih
    simp only [pf_zero,prod_const_one,one_mul,mul_one] at he
    convert he using 1
    ring

/-- This inequality is preserved by finite sums and nonnegative multiples. -/
def JetBound (k : ℕ) (f : ℝ → ℝ) : Prop :=
  ∃ a b, Jet f a b ∧ ∀ r : ℝ, 0 ≤ b - 2 * (k+1:ℝ) * r * a + k * (k+1:ℝ) * r^2 * f 0

namespace JetBound

variable {f g : ℝ → ℝ}

theorem prod (s : Finset ι) (b : ι → ℝ) :
    JetBound s.card (fun t => ∏ i ∈ s, pf (b i) t) := by
  refine ⟨_,_,prod_jet s b,fun r => ?_⟩
  have he := sum_nonneg (s := s) fun i _ => sq_nonneg (b i - r)
  simp only [sub_sq,sum_add_distrib,sum_sub_distrib,← sum_mul,← mul_sum,sum_const,nsmul_eq_mul] at he
  simp only [pf_zero,prod_const_one]
  linarith only [sq_nonneg ((∑ i ∈ s, b i) - s.card * r),he]

theorem add (hf : JetBound k f) (hg : JetBound k g) : JetBound k (fun t => f t + g t) := by
  obtain ⟨_,_,h1,h2⟩ := hf
  obtain ⟨_,_,h3,h4⟩ := hg
  exact ⟨_,_,h1.add h3,fun r => by linarith only [h2 r,h4 r]⟩

theorem mul {w : ℝ} (hf : JetBound k f) (hw : 0 ≤ w) :
    JetBound k (fun t => f t * w) := by
  obtain ⟨a,b,h1,h2⟩ := hf
  refine ⟨_,_,h1.mul (Jet.const w),fun r => ?_⟩
  linarith only [mul_nonneg (h2 r) hw]

theorem sum (s : Finset ι) (f : ι → ℝ → ℝ) (h : ∀ i, JetBound k (f i)) :
    JetBound k (fun t => ∑ i ∈ s, f i t) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [sum_empty]
    exact ⟨_,_,Jet.const 0,fun _ => by simp⟩
  | insert j s hj ih =>
    simp only [sum_insert hj]
    exact (h j).add ih

theorem reciprocal (hk : 1 ≤ k) (hf : JetBound k f) (hp : 0 < f 0) :
    ∃ a b, Jet (fun t => f t ^ (-(1:ℝ)/k)) a b ∧ b ≤ 0 := by
  obtain ⟨a,b,hj,h⟩ := hf
  refine ⟨_,_,hj.rpow hp _,?_⟩
  have h0 : 0 < (k:ℝ) := by exact_mod_cast (show 0 < k by omega)
  have he := h (a/(k*f 0))
  have hr := Real.rpow_pos_of_pos hp (-(1:ℝ)/k)
  rw [Real.rpow_sub_one hp.ne',Real.rpow_sub_one hp.ne']
  field_simp at he ⊢
  rw [neg_div] at hr
  linarith only [mul_le_mul_of_nonneg_right he hr.le]

end JetBound

end CapillaryLp

