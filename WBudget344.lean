module

public import Label344

@[expose] public section

/-! An output column line among labels missed by one first direction
has no second test and hence has size at most two. -/
namespace Rect33
open Matrix Module MMRank Projection44 Rank344 Rank39
noncomputable section
variable {K I : Type*} [Field K] [Fintype I]
open scoped Classical
abbrev labelForm (a : Rect K I) (η : V K) (i : I) : Five.Form K :=
  (dotProductBilin K K).flip (points a η i)
abbrev output (a : Rect K I) (i : I) : Five.Output K := (a.W i).vecMulLinear

variable (a : Rect K I) (η : V K) (u : Three K) (un : u ≠ 0) (n : Normal a η)

theorem label_eval (i : I) : labelForm a η i u = rectWord a η u i :=
  (rectWord_value _ _ _ _).symm

theorem gamma_at (p : Three K) (b : V K) (i : I) :
    a.toCoefficients.gamma (vecMulVec p b) i = p ⬝ᵥ output a i b := by
  change trace (a.W i * vecMulVec p b) = p ⬝ᵥ (b ᵥ* a.W i)
  rw [mul_vecMulVec,trace_vecMulVec,dotProduct_comm p,← dotProduct_mulVec,dotProduct_comm]

include un n
theorem beta_absent (B : M4 K) (h : ∀ i, rectWord a η u i ≠ 0 → a.toCoefficients.beta B i = 0) :
    a.toCoefficients.beta B = 0 := by
  have e : rectWord a η u * a.toCoefficients.beta B = 0 := by
    funext i
    rw [Pi.mul_apply,Pi.zero_apply]
    by_cases hi : rectWord a η u i = 0
    · rw [hi,zero_mul]
    rw [h i hi,mul_zero]
  have z : B *ᵥ η = 0 := by
    have hz := gammaOut_mul a (vecMulVec η u) B
    change gammaOut a (rectWord a η u * a.toCoefficients.beta B) = _ at hz
    rw [e,map_zero,mul_vecMulVec] at hz
    exact ((outerProduct_eq_zero_iff _ _).mp hz.symm).resolve_right un
  have mem : a.toCoefficients.beta B ∈ rectB a η := by
    refine ⟨B,(mem_matricesInto _ _).mpr ?_,rfl⟩
    rintro _ ⟨x,rfl⟩
    change η ⬝ᵥ (x ᵥ* B) = 0
    rw [dotProduct_comm,← dotProduct_mulVec,z,dotProduct_zero]
  have mn : rectWord a η u ≠ 0 := fun ht =>
    un (rectWord_inj a η n.nonzero (ht.trans (map_zero _).symm))
  exact (n.nz _ ⟨_,(hyperplaneInput η u).property,rfl⟩ _ mem e).resolve_left mn

theorem output_line (hr : Fintype.card I = 32) (G : Set I)
    (miss : ∀ i ∈ G, rectWord a η u i = 0)
    (L : Submodule K (V K)) (d : finrank K L = 1)
    (cols : ∀ i ∈ G, (a.W i).transpose ∈ matricesInto (S:=Fin 3) L) :
    G.ncard ≤ 2 := by
  let c := a.rotate.rotate
  have bot : c.toCoefficients.supportedTests G = ⊥ := by
    apply eq_bot_iff.mpr
    intro B hb
    rw [Submodule.mem_bot]
    apply a.beta_injective
    rw [map_zero]
    apply beta_absent a η u un n
    intro i hi
    exact (Coefficients.mem_supportedTests _ _ _).mp hb i (fun m => hi (miss i m))
  have h := c.reflect.exterior_pair_budget L G cols
  rw [← (c.supportedTestsRadicalEquiv L G cols).finrank_eq,bot,finrank_bot,d,Fintype.card_fin] at h
  obtain ⟨r,⟨b⟩,eq⟩ := c.reflect.exists_rectangular_compression L G cols
  have quotient : finrank K ((Fin 4 → K) ⧸ L) = 3 := by
    rw [Submodule.finrank_quotient,d,Module.finrank_fintype_fun_eq_card,Fintype.card_fin]
  have low : 27 ≤ r :=
    (show ∀ b : ExactAlgorithm K (Fin 3) (Fin (finrank K ((Fin 4 → K) ⧸ L))) (Fin 4) (Fin r),
      27 ≤ r by rw [quotient];intro b;simpa using Rank334.lower334_27 b) b
  rw [← eq] at h
  have count := G.ncard_add_ncard_compl
  rw [Nat.card_eq_fintype_card,hr] at count
  omega

theorem along_count (hr : Fintype.card I = 32) (G : Set I)
    (miss : ∀ i ∈ G, rectWord a η u i = 0)
    (σ : Module.Dual K (V K)) (sn : σ ≠ 0) :
    {i : G | Five.along σ (output a i.val)}.ncard ≤ 2 := by
  let E := {i : G | Five.along σ (output a i.val)}
  let J := Subtype.val '' E
  obtain ⟨s,hs⟩ := (dotProductEquiv K (Fin 4)).surjective σ
  have nn : s ≠ 0 := fun e => sn (by rw [← hs,e,map_zero])
  have cols (i : I) (hi : i ∈ J) :
      (a.W i).transpose ∈ matricesInto (S := Fin 3) (Submodule.span K {s}) := by
    obtain ⟨i,hi,rfl⟩ := hi
    apply (mem_matricesInto _ _).mpr
    rintro _ ⟨x,rfl⟩
    rw [vecMulLinear_apply,vecMul_transpose,
      ← coordinateOrthogonal_involutive (Submodule.span K {s})]
    intro y hy
    have hy' : y ∈ σ.ker := by
      rw [← hs,LinearMap.mem_ker]
      exact hy _ (Submodule.mem_span_singleton_self _)
    have z : y ᵥ* a.W i.val = 0 := hi hy'
    change y ⬝ᵥ (a.W i.val *ᵥ x) = 0
    rw [dotProduct_mulVec,z,zero_dotProduct]
  have small := output_line a η u un n hr J
    (by rintro _ ⟨i,_,rfl⟩;exact miss _ i.property) _ (finrank_span_singleton nn) cols
  unfold J at small
  rw [Set.ncard_image_of_injective E Subtype.val_injective] at small
  exact small

end
end Rect33

#print axioms Rect33.along_count

