module

public import PairSamples

@[expose] public section

/-! Evaluate degree-eleven homogeneous polynomials at the numerator
and denominator of a linear rational function, allowing a pole. -/
namespace Rank39
open Polynomial Module
noncomputable section
variable {K I : Type*} [Field K] [Fintype I]


variable (f p q : K[X])

def atRatio : K[X] :=
  ∑ j ∈ Finset.range 12, C (f.coeff j) * p^j * q^(11-j)

omit [Fintype I] in
theorem ratio_degree (hp : p.natDegree ≤ 1) (hq : q.natDegree ≤ 1) :
    (atRatio f p q).natDegree ≤ 11 := by
  apply natDegree_sum_le_of_forall_le
  intro j hj
  have a := natDegree_mul_le_of_le (p := C (f.coeff j)) (q := p^j)
    (show (C (f.coeff j)).natDegree ≤ 0 by simp)
    (show (p^j).natDegree ≤ j by rw [natDegree_pow]; simpa using Nat.mul_le_mul_left j hp)
  have b : (q^(11-j)).natDegree ≤ 11-j := by
    rw [natDegree_pow]
    simpa using Nat.mul_le_mul_left (11-j) hq
  exact (natDegree_mul_le_of_le a b).trans (by rw [Finset.mem_range] at hj; omega)

omit [Fintype I] in
theorem ratio_eval (hf : f.natDegree ≤ 11) (x y : K) (h : p.eval x = y * q.eval x) :
    (atRatio f p q).eval x = f.eval y * (q.eval x)^11 := by
  rw [atRatio,eval_finsetSum,eval_eq_sum_range' (n := 12) (show f.natDegree < 12 by omega) y,
    Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro j hj
  rw [eval_mul,eval_mul,eval_C,eval_pow,h,mul_pow,eval_pow]
  rw [Finset.mem_range] at hj
  have hpow : (q.eval x)^j * (q.eval x)^(11-j) = (q.eval x)^11 := by
    rw [← pow_add,Nat.add_sub_of_le (by omega : j ≤ 11)]
  rw [← mul_assoc, mul_assoc (f.coeff j * y^j), hpow]

omit [Fintype I] in
theorem ratio_infinity (x : K) (h : q.eval x = 0) :
    (atRatio f p q).eval x = f.coeff 11 * (p.eval x)^11 := by
  rw [atRatio,eval_finsetSum,Finset.sum_eq_single_of_mem 11 (by decide)]
  · simp
  · intro j hj hn
    rw [Finset.mem_range] at hj
    rw [eval_mul,eval_pow,h,zero_pow (by omega : 11-j ≠ 0),mul_zero]

end
end Rank39
