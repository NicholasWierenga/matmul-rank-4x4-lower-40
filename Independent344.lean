module

public import PlaneCode344

@[expose] public section

/-! Minimality excludes both linear dependencies of first-output
pairs and a repeated direction of the first and second coefficients. -/
namespace Rect33.Two
open Matrix Module MMRank Projection44 Rank344 Rank39
noncomputable section
open scoped Classical
variable {K I : Type*} [Field K] [Fintype I]

variable (a : Rect K I) (hr : Fintype.card I = 32)
include hr

theorem independent (y : I → K)
    (zero : ∀ A, gammaOut a (a.toCoefficients.alpha A * y) = 0) : y = 0 := by
  funext i
  by_contra yi
  change y i ≠ 0 at yi
  let β := fun j => (LinearMap.proj j).comp a.toCoefficients.beta
  let β' := fun j => β j - (y j / y i) • β i
  let α := fun j => (LinearMap.proj j).comp a.toCoefficients.alpha
  have eval (A : M4 K) (B : Test K) :
      A * B = ∑ j, (β' j A * α j B) • a.W j := by
    let c := β i A / y i
    have h : (∑ j, (c * (α j B * y j)) • a.W j) = 0 := by
      have z := zero B
      rw [gammaOut,Fintype.linearCombination_apply] at z
      have e := congrArg (fun x : Test K => c • x) z
      simp only [Finset.smul_sum,smul_smul,Pi.mul_apply,smul_zero] at e
      exact e
    rw [a.exact_formula,Coefficients.evaluate,
      ← sub_zero (∑ j, (trace (a.U j * B) * trace (a.V j * A)) • a.W j),← h,
      ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro j _
    rw [← sub_smul]
    change (α j B * β j A - c * (α j B * y j)) • a.W j = _
    have defn : β' j A = β j A - y j / y i * β i A := rfl
    rw [defn]
    congr 1
    unfold c
    ring
  let T := {j : I // j ≠ i}
  have reduced (A : M4 K) (B : Test K) :
      A * B = ∑ j : T, (β' j.val A * α j.val B) • a.W j.val := by
    rw [eval]
    apply Finset.sum_congr_set {j | j ≠ i} _ _ (fun _ _ => rfl)
    intro j hj
    have he : j = i := by simpa using hj
    subst j
    simp [β',div_self yi]
  obtain ⟨b⟩ := Rank344.from_linear_forms (fun j : T => β' j.val)
    (fun j => α j.val) (fun j => a.W j.val) reduced
  have low := Rank39.rectangular_bound b
  have hi : Fintype.card T < Fintype.card I :=
    Fintype.card_subtype_lt (p:=fun j : I => j ≠ i) (x:=i) (by simp)
  omega

theorem combined (i j : I) (ne : i ≠ j) (c d : K)
    (hu : a.U j = c • a.U i) (hv : a.V j = d • a.V i) : False := by
  let W (k : I) := (a.W k + if k = i then (c*d) • a.W j else 0) -
    (if k = j then a.W j else 0)
  have wz : W j = 0 := by simp [W,ne.symm]
  let G := {k : I | k ≠ j}
  let b : Rect K G := {
    U := fun k => a.U k.val
    V := fun k => a.V k.val
    W := fun k => W k.val
    exact_formula := by
      intro A B
      let f (k : I) := trace (a.U k * A) * trace (a.V k * B)
      have e : f j = f i * (c*d) := by
        unfold f
        rw [hu,hv,Matrix.smul_mul,Matrix.smul_mul,trace_smul,trace_smul,smul_eq_mul,smul_eq_mul]
        ring
      have sum : B*A = ∑ k, f k • W k := by
        rw [a.exact_formula A B]
        change (∑ k, f k • a.W k) = _
        simp [W,smul_sub,smul_add,Finset.sum_add_distrib,Finset.sum_sub_distrib,
          smul_ite,e,smul_smul]
      rw [sum]
      apply Finset.sum_congr_set G
      · intro k hk
        rfl
      intro k hk
      have e : k = j := by simpa [G] using hk
      rw [e,wz,smul_zero] }
  have low := Rank39.rectangular_bound b
  have lt : Fintype.card G < Fintype.card I :=
    Fintype.card_subtype_lt (show ¬ j ≠ j from not_not.mpr rfl)
  omega

end
end Rect33.Two

#print axioms Rect33.Two.independent
#print axioms Rect33.Two.combined

