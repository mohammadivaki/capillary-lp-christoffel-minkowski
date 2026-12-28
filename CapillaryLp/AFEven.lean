import CapillaryLp.AFEqualityStep

/-! # Equality for the mixed volumes with the model cap -/
noncomputable section

open Set Metric Filter Topology
open scoped RealInnerProductSpace ContDiff

namespace CapillaryLp

variable {n : ℕ} {R : ℝ} {u v : E n → ℝ} {x y : E n}

open MeasureTheory ConvexBody Matrix

variable {g f l m U W : E n → ℝ} {a b c t : ℝ} {k : ℕ}

variable {X : Fin n → Caps (n+1) R} {A B V : Caps (n+1) R}

theorem pairing_equality_mv (hn : 0 < n) (hR : 0 < R) (hu : Cap R u) (hv : Cap R v)
    (hpu : Positive R u) (hpv : Positive R v) (hk : k ≤ n)
    (he : pairing R k u u ^ k * pairing R k v v = pairing R k v u ^ (k+1)) :
    mixedVolume (Fin.cons (solid R u) (copies n k (solid R u) (solid R (model R)))) ^ k *
      mixedVolume (Fin.cons (solid R v) (copies n k (solid R v) (solid R (model R)))) =
      mixedVolume (Fin.cons (solid R v) (copies n k (solid R u) (solid R (model R)))) ^ (k+1) := by
  rw [pairing_mv hn hR hu hu hpu hk,pairing_mv hn hR hv hv hpv hk,
    pairing_mv hn hR hu hv hpv hk,mul_pow,mul_pow,pow_succ (n+1:ℝ),
    mul_mul_mul_comm] at he
  exact mul_left_cancel₀ (by positivity : ((n:ℝ)+1) ^ k * (n+1) ≠ 0) he

theorem mixedPair_equality {A B C : Caps (n+1) R}
    (hR : 0 < R) (ha : Positive R A.val) (hb : Positive R B.val) (hc : Positive R C.val)
    (hk : k+1 ≤ n+1)
    (he : mixedVolume (Fin.cons (solid R A.val)
        (copies (n+1) (k+1) (solid R A.val) (solid R C.val))) ^ (k+1) *
      mixedVolume (Fin.cons (solid R B.val)
        (copies (n+1) (k+1) (solid R B.val) (solid R C.val))) =
      mixedVolume (Fin.cons (solid R B.val)
        (copies (n+1) (k+1) (solid R A.val) (solid R C.val))) ^ (k+2)) :
    mixedPair (copies n k A C) A A * mixedPair (copies n k A C) B B =
      mixedPair (copies n k A C) A B ^ 2 := by
  have hh := af_equality_step (solid_interior (by omega) hR A.property ha)
    (solid_interior (by omega) hR B.property hb) (solid_interior (by omega) hR C.property hc) hk he
  have hi : (fun i => solid R (copies n k A C i).val) =
      copies n k (solid R A.val) (solid R C.val) := by
    funext i
    unfold copies
    split <;> rfl
  simp only [mixedPair_cons hR,hi]
  rw [mul_mul_mul_comm,hh,mul_pow,← sq]

theorem pairing_af_even (hn : 2 ≤ n) (hR : 0 < R) (hu : Cap R u) (hv : Cap R v)
    (heu : EvenOn R u) (hev : EvenOn R v) (hk : 1 ≤ k) (hkn : k ≤ n)
    (he : pairing R k u u ^ k * pairing R k v v = pairing R k v u ^ (k+1)) :
    ∃ c : ℝ, 0 < c ∧ EqOn v (c • u) (disk n R) := by
  obtain ⟨m,rfl⟩ : ∃ m, n = m+2 := ⟨n-2,by omega⟩
  obtain ⟨j,rfl⟩ : ∃ j, k = j+1 := ⟨k-1,by omega⟩
  have hp : Positive R u := fun _ hx => hu.support_pos (by omega) hR heu hx
  have hq : Positive R v := fun _ hx => hv.support_pos (by omega) hR hev hx
  let A : Caps (m+2) R := ⟨u,hu⟩
  let B : Caps (m+2) R := ⟨v,hv⟩
  let C : Caps (m+2) R := ⟨model R,model_cap _ _⟩
  exact mixed_af_even (A:=A) (B:=B) hR heu hev
    (mixedPair_equality (A:=A) (B:=B) (C:=C) hR hp hq (model_positive _ hR) hkn
      (pairing_equality_mv (by omega) hR hu hv hp hq hkn he))

end CapillaryLp

