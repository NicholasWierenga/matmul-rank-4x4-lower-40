module

public import DoubleRestriction40
public import Differentials40

@[expose] public section

/-! Differentiation on the fixed coefficient system. -/
namespace Length39.Three
open Matrix Module MMRank Projection44 Rank38 Square39 Moving39 Rank344 Five39 High39
noncomputable section
variable {K I : Type*} [Field K] [CharZero K] [Fintype I]

def entries (a : Square K I) : Set K :=
  Set.range (fun p : I × Fin 4 × Fin 4 => a.U p.1 p.2.1 p.2.2) ∪
  Set.range (fun p : I × Fin 4 × Fin 4 => a.V p.1 p.2.1 p.2.2)

omit [CharZero K] in
theorem entries_finite (a : Square K I) : (entries a).Finite :=
  (Set.finite_range _).union (Set.finite_range _)

def tangent (δ : Derivation ℚ K K) (A : M4 K) : M4 K :=
  Matrix.of (fun i j => δ (A i j))

variable {a : Square K I} {f η s t x y : V K} {z : fullZ a f}

structure Fixed (a : Square K I) (f : V K) (δ : Derivation ℚ K K) : Prop where
  zero : ∀ c ∈ entries a, δ c = 0
  col : ∀ i, δ (f i) = 0

namespace Fixed
variable {δ : Derivation ℚ K K} (e : Fixed a f δ)
include e

theorem words_diff (s : V K) (i : I) :
    δ (words a f s i) = words a f (δ ∘ s) i := by
  have h (j k : Fin 4) : δ (a.U i j k) = 0 := e.zero _ (Or.inl ⟨(i,j,k),rfl⟩)
  rw [words_apply,words_apply]
  unfold pts
  simp [dotProduct,Matrix.mulVec,Derivation.leibniz,e.col,h,mul_comm]

theorem beta_diff (B : M4 K) (i : I) :
    δ (a.toCoefficients.beta B i) = a.toCoefficients.beta (tangent δ B) i := by
  have h (j k : Fin 4) : δ (a.V i j k) = 0 := e.zero _ (Or.inr ⟨(i,j,k),rfl⟩)
  change δ (trace (a.V i * B)) = trace (a.V i * tangent δ B)
  simp [Matrix.trace,Matrix.diag,Matrix.mul_apply,Derivation.leibniz,h,tangent]

theorem tangent_into (B : M4 K) (hb : B ∈ matricesInto (S := Fin 4) (coordinateHyperplane f)) :
    tangent δ B ∈ matricesInto (S := Fin 4) (coordinateHyperplane f) := by
  have row (i : Fin 4) : f ⬝ᵥ B i = 0 := by
    have test : f ⬝ᵥ ((Pi.single i 1) ᵥ* B) = 0 :=
      (mem_matricesInto _ _).mp hb ⟨_,rfl⟩
    simpa [Matrix.row] using test
  apply (mem_matricesInto _ _).mpr
  rintro _ ⟨v,rfl⟩
  change f ⬝ᵥ (v ᵥ* tangent δ B) = 0
  have eq : tangent δ B *ᵥ f = 0 := by
    funext i
    have h := congrArg δ (row i)
    simpa [Matrix.mulVec,dotProduct,Derivation.leibniz,e.col,tangent,mul_comm] using h
  rw [dotProduct_comm,← dotProduct_mulVec,eq,dotProduct_zero]

theorem tangent_code (s : V K) (z : fullZ a f) :
    a.toCoefficients.beta (tangent δ (realize a f z s) - realize a f z (δ ∘ s)) =
      words a f s * (δ ∘ z.val) := by
  rw [map_sub,beta_realize]
  funext i
  rw [Pi.sub_apply,← e.beta_diff,beta_realize,Pi.mul_apply,Pi.mul_apply,Pi.mul_apply,
    Derivation.leibniz,e.words_diff]
  simp only [Function.comp_apply,smul_eq_mul]
  ring

theorem tangent_member (hf : f ≠ 0) (z : fullZ a f) :
    δ ∘ z.val ∈ fullZ a f := by
  apply (fullZ_iff a f hf _).mpr
  intro s
  exact ⟨_,Submodule.sub_mem _ (e.tangent_into _ (realize_mem _ _ z s))
    (realize_mem _ _ z _),e.tangent_code s z⟩

theorem move (hf : f ≠ 0) (s : V K) (z : fullZ a f)
    (hs : realize a f z s = vecMulVec η x) :
    realize a f ⟨_,e.tangent_member hf z⟩ s + realize a f z (δ ∘ s) =
      vecMulVec (δ ∘ η) x + vecMulVec η (δ ∘ x) := by
  have eq : realize a f ⟨_,e.tangent_member hf z⟩ s =
      tangent δ (realize a f z s) - realize a f z (δ ∘ s) := by
    apply a.beta_injective
    rw [beta_realize,e.tangent_code]
  rw [eq,sub_add_cancel,hs]
  ext i j
  simp [tangent,vecMulVec,Derivation.leibniz,mul_comm,add_comm]

end Fixed

theorem movable_of_free (hf : f ≠ 0) (hη : FreeOver (entries a) η)
    (h : FreeOver (entries a ∪ Set.range η) f)
    (hs : realize a f z s = vecMulVec η x) (ht : realize a f z t = vecMulVec η y) :
    Movable a f η s t x y z := by
  intro p
  obtain ⟨δ,c,ep,ef⟩ := hη.pair h p 0
  have e : Fixed a f δ := ⟨c,ef⟩
  refine ⟨⟨_,e.tangent_member hf z⟩,δ ∘ s,δ ∘ t,δ ∘ x,δ ∘ y,?_⟩
  rw [← show δ ∘ η = p from funext ep]
  exact ⟨e.move hf _ _ hs,e.move hf _ _ ht⟩

end
end Length39.Three

#print axioms Length39.Three.movable_of_free
