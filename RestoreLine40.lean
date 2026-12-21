module

public import Multiplicity39

@[expose] public section

/-! One rank-one correction gives an exterior budget for coefficients proportional modulo a column line. -/
namespace Length39.Four
open Matrix Module MMRank Projection44 Rank38 Square39 Moving39 Rank344 Five39 High39
open High39.Last High39.Growth
noncomputable section
variable {K I : Type*} [Field K] [Fintype I]
variable {a : Square K I} {η : V K} {S : Set (V K)} {f g r s v : V K}


theorem restore_line (rect : RectBound K 3 33) (hr : Fintype.card I = 39)
    (G : Set I) (L : Submodule K (V K)) (d : finrank K L = 1)
    (X : M4 K) (u v : V K)
    (he : ∀ i ∈ G, (a.U i - trace (a.U i * vecMulVec u v) • X).transpose ∈
      matricesInto (S := Fin 4) L) :
    G.ncard ≤ 6 + finrank K (a.toCoefficients.supportedTests G) := by
  classical
  let T := I ⊕ Fin 4
  let inc : I → T := Sum.inl
  let H := inc '' G
  let A₀ := vecMulVec u v
  let U : T → M4 K := Sum.elim (fun i => a.U i - trace (a.U i * A₀) • X) (fun _ => X)
  let V' : T → M4 K := Sum.elim a.V (fun j => vecMulVec u (Pi.single j 1))
  let W : T → M4 K := Sum.elim a.W (fun j => vecMulVec (Pi.single j 1) v)
  have formula (A B : M4 K) : B*A = ∑ i, (trace (U i * A)*trace (V' i * B)) • W i := by
    let r := trace (X*A)
    let Y := A - r • A₀
    have tr (i : I) : trace (a.U i * Y) = trace ((a.U i - trace (a.U i * A₀) • X)*A) := by
      rw [show Y = A - r • A₀ from rfl,Matrix.mul_sub,Matrix.mul_smul,trace_sub,trace_smul,
        Matrix.sub_mul,Matrix.smul_mul,trace_sub,trace_smul,smul_eq_mul,smul_eq_mul,mul_comm r]
    have small : B*Y =
        ∑ i : I, (trace ((a.U i - trace (a.U i * A₀) • X)*A)*trace (a.V i * B)) • a.W i := by
      rw [a.exact_formula]
      simp only [Coefficients.evaluate,tr]
    rw [Fintype.sum_sum_type]
    change B*A = (∑ i : I, (trace ((a.U i - trace (a.U i * A₀) • X)*A)*trace (a.V i * B)) • a.W i) +
      (∑ j : Fin 4, (trace (X*A)*trace (vecMulVec u (Pi.single j 1) * B)) •
        vecMulVec (Pi.single j 1) v)
    rw [← small,rank_one_formula,show Y = A-r • A₀ from rfl,Matrix.mul_sub,Matrix.mul_smul]
    exact (sub_add_cancel _ _).symm
  let b : Square K T := ⟨⟨U,V',W⟩,formula⟩
  have cols : ∀ i ∈ H, (b.U i).transpose ∈ matricesInto (S:=Fin 4) L := by
    rintro _ ⟨i,hi,rfl⟩
    exact he i hi
  have small : b.toCoefficients.supportedTests H ≤ a.toCoefficients.supportedTests G := by
    intro C hC
    rw [Coefficients.mem_supportedTests] at hC ⊢
    intro i hi
    apply hC (inc i)
    rintro ⟨j,hj,e⟩
    exact hi ((show Function.Injective inc from Sum.inl_injective) e ▸ hj)
  have low := external b L H cols d (r:=33) rect
  have hcard : Fintype.card T = 43 := by
    unfold T
    rw [Fintype.card_sum,Fintype.card_fin,hr]
  rw [show H.ncard = G.ncard from Set.ncard_image_of_injective G Sum.inl_injective,hcard] at low
  have := Submodule.finrank_mono small
  omega

end
end Length39.Four
