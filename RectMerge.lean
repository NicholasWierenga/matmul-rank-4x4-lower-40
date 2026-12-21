module

public import RectTop

@[expose] public section

/-! A repeated pair of proportional inputs would save one term. A
generic projection does not create new proportional middle labels. -/
namespace Rank39
open Matrix Module Projection44 MMRank
noncomputable section
variable {K I : Type*} [Field K] [Fintype I]

variable (a : Rect K I) (η θ : V K)

open Rank344

theorem cannot_merge (hr : Fintype.card I = 31) (i j : I) (hij : i ≠ j)
    (he : a.U i = a.U j) (c : K) (hc : a.V j = c • a.V i) : False := by
  classical
  let W (k : I) := (a.W k + if k = i then c • a.W j else 0) -
    (if k = j then a.W j else 0)
  have wz : W j = 0 := by simp [W,hij.symm]
  let G := {k : I | k ≠ j}
  let b : Rect K G := {
    U := fun k => a.U k.val
    V := fun k => a.V k.val
    W := fun k => W k.val
    exact_formula := by
      intro A B
      let mul (k : I) := trace (a.U k * A) * trace (a.V k * B)
      have e : mul j = mul i * c := by
        unfold mul
        rw [← he,hc,Matrix.smul_mul,trace_smul,smul_eq_mul]
        ring
      have sum : B*A = ∑ k, mul k • W k := by
        rw [a.exact_formula A B]
        change (∑ k, mul k • a.W k) = _
        simp [W,smul_sub,smul_add,Finset.sum_add_distrib,Finset.sum_sub_distrib,
          smul_ite,e,smul_smul]
      rw [sum]
      apply Finset.sum_congr_set G
      · intro k hk
        rfl
      intro k hk
      have e : k = j := by simpa [G] using hk
      rw [e,wz,smul_zero] }
  have low := Rank344.lower344 b rfl rfl rfl
  have lt : Fintype.card G < Fintype.card I :=
    Fintype.card_subtype_lt (show ¬ j ≠ j from not_not.mpr rfl)
  omega

theorem middle_from_word (safe : initialSafe a η) (i j : I) (c : K)
    (e : ∀ x ∈ rectB a η, x j = c * x i) :
    a.V j = c • a.V i := by
  have col (k : Fin 4) : a.V j *ᵥ Pi.single k 1 - c • (a.V i *ᵥ Pi.single k 1) = 0 := by
    let x : V K := Pi.single k 1
    let y := a.V j *ᵥ x - c • (a.V i *ᵥ x)
    have hy : y ∈ twoColumns a i j x :=
      Submodule.sub_mem _ (Submodule.mem_sup_right (Submodule.subset_span (Set.mem_singleton _)))
        (Submodule.smul_mem _ _ (Submodule.mem_sup_left (Submodule.subset_span (Set.mem_singleton _))))
    have line : y ∈ Submodule.span K {η} := by
      rw [← coordinateOrthogonal_involutive (Submodule.span K {η})]
      intro z hz
      have h1 : z ⬝ᵥ η = 0 := by
        rw [dotProduct_comm]
        exact hz _ (Submodule.subset_span (Set.mem_singleton _))
      have test := e _ (test_rect a η x z h1)
      change trace (a.V j * vecMulVec x z) = c * trace (a.V i * vecMulVec x z) at test
      rw [mul_vecMulVec,mul_vecMulVec,trace_vecMulVec,trace_vecMulVec] at test
      change z ⬝ᵥ (a.V j *ᵥ x - c • (a.V i *ᵥ x)) = 0
      rw [dotProduct_sub,dotProduct_smul,smul_eq_mul,dotProduct_comm z,dotProduct_comm z]
      exact sub_eq_zero.mpr test
    change y = 0
    obtain ⟨r,er⟩ := Submodule.mem_span_singleton.mp line
    by_cases rn : r = 0
    · rw [← er,rn,zero_smul]
    exact (safe i j k ((Submodule.smul_mem_iff _ rn).mp (er.symm ▸ hy))).elim
  ext r k
  simpa using congrFun (sub_eq_zero.mp (col k)) r

theorem live_rect (safe : initialSafe a η) (nz : ∀ i, a.V i ≠ 0) (i : I) :
    active (rectB a η) i := by
  by_contra h
  have he := middle_from_word a η safe i i 0 fun x hx =>
    (show x i = 0 from by_contra fun hn => h ⟨_,hx,hn⟩).trans (zero_mul _).symm
  exact nz i (he.trans (zero_smul _ _))

end
end Rank39
