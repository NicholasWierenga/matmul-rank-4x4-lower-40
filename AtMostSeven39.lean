module

public import MixedProduct

@[expose] public section

/-! At length 39, projected dimension above seven is impossible.
The proof uses the 32-product rectangular bound. -/
namespace Length39
open Matrix Module MMRank Projection44 Rank38 Square39 Moving39 Rank344 Five39 High39
noncomputable section
variable {K I : Type*} [Field K] [Fintype I]
variable {a : Square K I} {η : V K} {J : Chart K} {u : P3 K}
variable {S : Set (V K)} {f g r s : V K}
variable {R : Test K} {n : ℕ}
variable {θ : V K}


theorem span_at_seven [IsAlgClosed K] (rd : Ready a η J R f)
    (hr : Fintype.card I = 39) (many : 7 ≤ finrank K (fullZ a η)) :
    finrank K (planeValues a η) = 4 := by
  have prep := as_prepared rd
  have high := full_five prep hr
  have low := at_least_four prep many
  by_contra ne
  have d : finrank K (planeValues a η) = 5 := by omega
  have big := full_dual rd hr many d
  have lim := dual_limit prep hr big
  omega

namespace Data
variable [IsAlgClosed K] (A : Data a η S n)
include A

theorem full_seven : finrank K (fullZ a η) ≤ 7 := by
  obtain ⟨f,hf⟩ := A.win.live
  obtain ⟨_,c,J,R,_,rd,_⟩ := A.win.center f hf
  rw [← full_dim_rescale a η A.win.prep.hη c]
  by_contra! bad
  exact bad.not_ge (upper_seven (as_prepared rd) A.thin (span_at_seven rd A.size (by omega)))

theorem seven : n ≤ 7 := by
  have l := A.full_seven
  have h := A.possible.eight
  omega

end Data

theorem high_reduction [IsAlgClosed K] (a : Square K I) (hn : a.toCoefficients.NonzeroTerms)
    (hr : Fintype.card I = 39) :
    ∃ b : Square K I, ∃ θ T m, Data b θ T m ∧ Possible m (finrank K (fullZ b θ)) ∧
      m ≤ 7 := by
  obtain ⟨b,θ,T,m,A,possible⟩ := reduction a hn hr
  exact ⟨b,θ,T,m,A,possible,A.seven⟩

end
end Length39
#print axioms Length39.dual_limit
#print axioms Length39.span_at_seven
#print axioms Length39.high_reduction
