module

public import EightForcesSeven

@[expose] public section

/-! A point word in the kernel of the output combination cannot
be supported on a class of identical first coefficients. -/
namespace High39.Growth
open Matrix Module MMRank Projection44 Rank38 Square39 Moving39 Rank344 Five39
noncomputable section
variable {K I : Type*} [Field K] [Fintype I]
variable {M B : Submodule K (I → K)}

variable {a : Square K I} {η : V K}

theorem no_redundancy (hr : Fintype.card I = 38) (y : I → K) (zero : gammaOut a y = 0)
    (i : I) (yi : y i ≠ 0) (same : ∀ j, y j ≠ 0 → a.U j = a.U i) : False := by
  classical
  let β := fun j => (LinearMap.proj j).comp a.toCoefficients.beta
  let β' := fun j => β j - (y j / y i) • β i
  let α := fun j => (LinearMap.proj j).comp a.toCoefficients.alpha
  have eval (A B : M4 K) :
      A * B = ∑ j, (β' j A * α j B) • a.W j := by
    let c := α i B * β i A / y i
    have h : (∑ j, (c*y j) • a.W j) = 0 := by
      simp only [mul_smul,← Finset.smul_sum]
      rw [gammaOut,Fintype.linearCombination_apply] at zero
      rw [zero,smul_zero]
    rw [a.exact_formula,Coefficients.evaluate,← sub_zero (∑ j, (trace (a.U j * B) * trace (a.V j * A)) • a.W j),
      ← h,← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro j _
    rw [← sub_smul]
    change (α j B * β j A - c * y j) • a.W j = _
    have defn : β' j A = β j A - y j / y i * β i A := rfl
    rw [defn]
    congr 1
    by_cases e : y j = 0
    · rw [e,mul_zero,zero_div,zero_mul,sub_zero,sub_zero,mul_comm]
    have eq : α j B = α i B := by
      change trace (a.U j * B) = trace (a.U i * B)
      rw [same j e]
    rw [eq]
    unfold c
    ring
  let T := {j : I // j ≠ i}
  have reduced (A B : M4 K) :
      A * B = ∑ j : T, (β' j.val A * α j.val B) • a.W j.val := by
    rw [eval]
    apply Finset.sum_congr_set {j | j ≠ i} _ _ (fun _ _ => rfl)
    intro j hj
    have he : j = i := by simpa using hj
    subst j
    simp [β',div_self yi]
  have low := square_length_ge_38 (fun j : T => β' j.val) (fun j => α j.val) (fun j => a.W j.val) reduced
  have hi : Fintype.card T < Fintype.card I :=
    Fintype.card_subtype_lt (p:=fun j : I => j ≠ i) (x:=i) (by simp)
  omega

end
end High39.Growth
