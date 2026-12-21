module

public import Bound334
public import MMRank.LinearRankSum

@[expose] public section

/-! A crossed flattening of the matrix multiplication tensor has rank
equal to the product of the three sizes. A simple term contributes the
rank of its first coefficient. -/
namespace Rank334
open MMRank Matrix Module Rank344
noncomputable section
variable {K I : Type*} [Field K] [Fintype I]
variable {X Y Z : Type*} [Fintype X] [Fintype Y] [Fintype Z]

theorem cross_sum (a : ExactAlgorithm K X Y Z I) :
    Fintype.card X * (Fintype.card Y * Fintype.card Z) ≤ ∑ i, (a.U i).rank := by
  classical
  let J := X × Y × Z
  let L (i : I) : Matrix J X K := Matrix.of fun r p =>
    if p = r.1 then a.V i r.2.1 r.2.2 else 0
  let R (i : I) : Matrix Y J K := Matrix.of fun q s =>
    if q = s.2.1 then a.W i s.2.2 s.1 else 0
  let B (i : I) := L i * a.U i * R i
  have e : ∑ i, B i = 1 := by
    ext ⟨p,q,s⟩ ⟨p',q',s'⟩
    have h := congrArg (fun A => A s' p')
      (a.exact_formula (Matrix.single q' p 1) (Matrix.single s q 1))
    simp [Coefficients.evaluate,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,trace_mul_single,
        Matrix.mul_apply,Matrix.single_apply,ite_and] at h
    rw [Matrix.sum_apply]
    simp [B,L,R,Matrix.mul_apply,← mul_assoc,mul_comm,Matrix.one_apply,
      Prod.mk.injEq,ite_and]
    by_cases eq : q = q' <;> by_cases es : s = s' <;>
      simpa [ite_and,eq_comm,mul_comm,mul_left_comm,mul_assoc,eq,es] using h.symm
  have hi := matrix_rank_sum_le B
  rw [e,rank_one] at hi
  simp only [J,Fintype.card_prod] at hi
  exact hi.trans (Finset.sum_le_sum fun i _ =>
    (rank_mul_le_left _ _).trans (rank_mul_le_right _ _))

theorem heavy (a : Alg K I) (hr : Fintype.card I = 26) :
    ∃ i, 1 < (a.U i).rank := by
  by_contra! h
  have d := (cross_sum a).trans
    (Finset.sum_le_sum (s := Finset.univ) (fun i _ => h i))
  simp [hr] at d

end
end Rank334

#print axioms Rank334.cross_sum
