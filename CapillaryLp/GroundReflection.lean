import CapillaryLp.Exposed
import CapillaryLp.SupportLimit
import CapillaryLp.SupportBounds

/-! # The union with the reflection in the supporting hyperplane -/
noncomputable section

open Set Metric Filter Topology
open scoped RealInnerProductSpace ContDiff

namespace CapillaryLp

variable {n : ℕ} {R : ℝ} {u v : E n → ℝ} {x y : E n}

variable {S T Ω : Set (E n)} {F G : E n → E n} {f g : E n → ℝ} {θ : ℝ} {k : ℕ}

open MeasureTheory Steiner
open scoped Pointwise

namespace Double

variable {K : Solid (n+1)} {z w₀ : Space n} {q : E (n+1)} {a b c M p : ℝ}

def mirror (q : E (n+1)) : E (n+1) :=
  ambient n (((ambient n).symm q).1, -((ambient n).symm q).2)

@[simp] theorem mirror_apply (z : Space n) :
    mirror (ambient n z) = ambient n (z.1,-z.2) := by simp [mirror]

theorem mirror_cont (n : ℕ) : Continuous (mirror (n:=n)) := by
  unfold mirror
  fun_prop

def unionSet (K : Solid (n+1)) : Set (E (n+1)) :=
  (K : Set (E (n+1))) ∪ mirror '' (K : Set (E (n+1)))

theorem mem_union (K : Solid (n+1)) (z : Space n) :
    ambient n z ∈ unionSet K ↔ ambient n z ∈ K ∨ ambient n (z.1,-z.2) ∈ K := by
  refine or_congr_right ⟨?_,fun h => ⟨_,h,by simp⟩⟩
  rintro ⟨q,hq,he⟩
  obtain ⟨v,rfl⟩ := (ambient n).surjective q
  rw [mirror_apply] at he
  rw [← (ambient n).injective he]
  simpa using hq

theorem mem_union_solid (hn : 0 < n) (hR : 0 < R) (hu : Cap R u) :
    ambient n z ∈ unionSet (solid R u) ↔ ∀ x ∈ disk n R, ⟪z.1,x⟫ + |z.2| ≤ u x := by
  rw [mem_union,mem_solid hn hR hu,mem_solid hn hR hu]
  constructor
  · rintro (hz|hz)
    · rw [abs_of_nonneg hz.1]
      exact hz.2
    · rw [abs_of_nonpos (neg_nonneg.mp hz.1)]
      exact hz.2
  · intro h
    rcases le_total 0 z.2 with hz|hz
    · rw [abs_of_nonneg hz] at h
      exact Or.inl ⟨hz,h⟩
    · rw [abs_of_nonpos hz] at h
      exact Or.inr ⟨neg_nonneg.mpr hz,h⟩

theorem union_convex (hn : 0 < n) (hR : 0 < R) (hu : Cap R u) :
    Convex ℝ (unionSet (solid R u)) := by
  intro q hq q' hq' a b ha hb hab
  obtain ⟨z,rfl⟩ := (ambient n).surjective q
  obtain ⟨w,rfl⟩ := (ambient n).surjective q'
  rw [← map_smul,← map_smul,← map_add,mem_union_solid hn hR hu]
  intro x hx
  have h := (mem_union_solid hn hR hu).mp hq x hx
  have h' := (mem_union_solid hn hR hu).mp hq' x hx
  simp only [Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,smul_eq_mul,
    inner_add_left,real_inner_smul_left]
  have he := abs_add_le (a*z.2) (b*w.2)
  rw [abs_mul,abs_mul,abs_of_nonneg ha,abs_of_nonneg hb] at he
  linarith only [he,mul_le_mul_of_nonneg_left h ha,mul_le_mul_of_nonneg_left h' hb,
    congrArg (· * u x) hab]

def reflected (K : Solid (n+1)) : Solid (n+1) := by
  classical
  exact if h : Convex ℝ (unionSet K) then
    ⟨unionSet K,h,K.isCompact.union (K.isCompact.image (mirror_cont n)),
      K.nonempty.mono subset_union_left⟩
    else K

theorem coe_reflected (hn : 0 < n) (hR : 0 < R) (hu : Cap R u) :
    (reflected (solid R u) : Set (E (n+1))) = unionSet (solid R u) := by
  rw [reflected,dite_eq_left (union_convex hn hR hu)]
  rfl

theorem mem_reflected (hn : 0 < n) (hR : 0 < R) (hu : Cap R u) :
    ambient n z ∈ reflected (solid R u) ↔ ∀ x ∈ disk n R, ⟪z.1,x⟫ + |z.2| ≤ u x := by
  change ambient n z ∈ (reflected (solid R u) : Set (E (n+1))) ↔ _
  rw [coe_reflected hn hR hu,mem_union_solid hn hR hu]

theorem reflected_symmetric (hn : 0 < n) (hR : 0 < R) (hu : Cap R u) (he : EvenOn R u) :
    symmetric (reflected (solid R u)) := by
  intro q hq
  obtain ⟨z,rfl⟩ := (ambient n).surjective q
  rw [← map_neg,mem_reflected hn hR hu]
  intro x hx
  have h := (mem_reflected hn hR hu).mp hq (-x) (by simpa using hx)
  simpa only [Prod.fst_neg,Prod.snd_neg,abs_neg,inner_neg_left,inner_neg_right,he x hx] using h

theorem reflected_patch (hn : 0 < n) (hR : 0 < R) (hu : Cap R u) :
    Patch (reflected (solid R u)) R u := by
  have ht := solid_patch hn hR hu
  constructor
  · intro x hx
    change ambient n (point u x) ∈ (reflected (solid R u) : Set (E (n+1)))
    rw [coe_reflected hn hR hu]
    exact Or.inl (ht.mem _ hx)
  · intro z hz x hx
    exact (add_le_add_right (le_abs_self z.2) _).trans ((mem_reflected hn hR hu).mp hz x hx)
  · intro z hz x hx h
    have hh := (mem_reflected hn hR hu).mp hz
    have hs : 0 ≤ z.2 := by
      unfold plane at h
      linarith only [hh x hx,h,neg_le_abs z.2]
    rw [abs_of_nonneg hs] at hh
    exact ht.eq z ((mem_solid hn hR hu).mpr ⟨hs,hh⟩) x hx h


end Double

end CapillaryLp

