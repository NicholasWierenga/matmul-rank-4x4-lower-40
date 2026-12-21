module

public import DiagonalGap40

@[expose] public section

/-! Diagonality throughout the entire column space would make the
extra defect a second-factor word, contrary to its definition. -/
namespace Length39.DoubleColumn
open Matrix Module MMRank Projection44 Rank38 Square39 Moving39 Rank344 Five39 High39
open High39.Last
noncomputable section
variable {K I : Type*} [Field K] [Fintype I]
variable {a : Square K I} {η θ : V K} {S : Set (V K)} {n : ℕ} {y : I → K}


theorem no_relation (hr : Fintype.card I = 39) (y : I → K)
    (zero : ∀ C, gammaOut a (a.toCoefficients.alpha C * y) = 0) : y = 0 := by
  classical
  by_contra ne
  obtain ⟨i,hi⟩ := Function.ne_iff.mp ne
  have yi : y i ≠ 0 := hi
  let β := fun j => (LinearMap.proj j).comp a.toCoefficients.beta
  let β' := fun j => β j - (y j / y i) • β i
  let α := fun j => (LinearMap.proj j).comp a.toCoefficients.alpha
  have eval (A B : M4 K) :
      A * B = ∑ j, (β' j A * α j B) • a.W j := by
    let c := β i A / y i
    have h : (∑ j, (c * (α j B * y j)) • a.W j) = 0 := by
      have h₀ := zero B
      rw [gammaOut,Fintype.linearCombination_apply] at h₀
      simp only [mul_smul c,← Finset.smul_sum]
      change c • (∑ j, (a.toCoefficients.alpha B * y) j • a.W j) = 0
      rw [h₀,smul_zero]
    rw [a.exact_formula,Coefficients.evaluate,
      ← sub_zero (∑ j, (trace (a.U j * B) * trace (a.V j * A)) • a.W j),
      ← h,← Finset.sum_sub_distrib]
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
  have reduced (A B : M4 K) :
      A * B = ∑ j : T, (β' j.val A * α j.val B) • a.W j.val := by
    rw [eval]
    apply Finset.sum_congr_set {j | j ≠ i} _ _ (fun _ _ => rfl)
    intro j hj
    have he : j = i := by simpa using hj
    subst j
    simp [β',div_self yi]
  have low := Rank39.square_length_ge_39 (fun j : T => β' j.val) (fun j => α j.val)
    (fun j => a.W j.val) reduced
  have top : Fintype.card T < Fintype.card I :=
    Fintype.card_subtype_lt (p:=fun j : I => j ≠ i) (x:=i) (by simp)
  omega

theorem Gap.impossible [IsAlgClosed K] (G : Gap a η) (A : Scene a η)
    (small : finrank K (dualTest a η).ker ≤ 15)
    (many : finrank K (planeValues a η) < finrank K (fullZ a η)) : False := by
  let B := G.recover.toMatrix'
  have output (θ v : V K) :
      gammaOut a (a.toCoefficients.alpha (vecMulVec θ v) * G.q) = B * vecMulVec θ v := by
    rw [mul_vecMulVec,show B *ᵥ θ = G.recover θ from LinearMap.toMatrix'_mulVec _ _]
    exact sub_eq_zero.mp (DFunLike.congr_fun (G.on_all A small many θ) v)
  have be : B *ᵥ η = 0 := by
    have zero (v : V K) : vecMulVec (B *ᵥ η) v = 0 := by
      rw [← mul_vecMulVec,← output]
      apply rowLinearEquiv.injective
      rw [map_zero]
      exact DFunLike.congr_fun (LinearMap.mem_ker.mp G.mem) v
    obtain ⟨v,vn⟩ := exists_ne (0 : V K)
    exact ((outerProduct_eq_zero_iff _ _).mp (zero v)).resolve_right vn
  have base : a.toCoefficients.beta B ∈ B0 a η := by
    refine ⟨B,(mem_matricesInto _ _).mpr ?_,rfl⟩
    rintro _ ⟨x,rfl⟩
    change η ⬝ᵥ (x ᵥ* B) = 0
    rw [dotProduct_comm,← dotProduct_mulVec,be,dotProduct_zero]
  have z : G.q - a.toCoefficients.beta B = 0 := by
    apply no_relation (a:=a) A.size
    intro C
    have sum : C = ∑ i, vecMulVec (fun j => C j i) (Pi.single i 1) := by
      ext i j
      simp [Matrix.sum_apply,vecMulVec,Pi.single_apply]
    rw [sum,map_sum,Finset.sum_mul,map_sum]
    apply Finset.sum_eq_zero
    intro i _
    rw [mul_sub,map_sub,output,gammaOut_mul,sub_self]
  exact one_ne_zero (G.one.symm.trans (LinearMap.mem_ker.mp (G.zero ((sub_eq_zero.mp z).symm ▸ base))))


end
end Length39.DoubleColumn


namespace Length39
open Matrix Module MMRank Projection44 Rank38 Square39 Moving39 Rank344 Five39 High39
open DoubleColumn
variable {K I : Type*} [Field K] [Fintype I] [IsAlgClosed K]
variable {a : Square K I} {η : V K} {S : Set (V K)} {n : ℕ}

theorem no_dual_26 (A : Data a η S n) (rect : RectBound K 3 33)
    (_pos : 0 < finrank K (planeValues a η))
    (many : finrank K (planeValues a η) < finrank K (fullZ a η))
    (high : finrank K (dualTest a η).range = 26) : False := by
  have B := scene_of_data A rect
  obtain ⟨⟨G⟩,small⟩ := gap_of_26 B high
  exact G.impossible B small many

end Length39
#print axioms Length39.no_dual_26
