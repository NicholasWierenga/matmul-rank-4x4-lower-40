module

public import SaturateBlock

@[expose] public section

/-! At product dimension fifteen, one wide label gives an
injective evaluation of the two-row symmetrizers. -/
namespace Square39
open Matrix Module MMRank Projection44
noncomputable section
variable {K I : Type*} [Field K] [Fintype I]
variable (a : Square K I)

open Rank38
variable (η : V K) (J : Chart K) (u v : P3 K)

theorem wide_choice (R : Test K) (fr : Frame a η J R)
    (hr : Fintype.card I = 38) (ind : Independent u v)
    (ha : finrank K (A2 a η J u v) ≤ 15) (om : omitted a η J u v = ∅) :
    ∃ c d : K, ∀ p : rowPairs a η J u v, c • p.val.1 + d • p.val.2 = 0 → p = 0 := by
  obtain ⟨i,big⟩ := large_label a hr
  let c := word a η J v i
  let d := -word a η J u i
  have nz : c ≠ 0 ∨ d ≠ 0 := by
    by_contra! h
    have hi : i ∈ omitted a η J u v := ⟨neg_eq_zero.mp h.2,h.1⟩
    rw [om] at hi
    exact hi
  let T := c • firstPair a η J u v + d • secondPair a η J u v
  have beta (z : Pairs a η J u v) : a.toCoefficients.beta (T z) i = 0 := by
    have e := congrFun (pair_relation a η J u v z) i
    simp only [T,LinearMap.add_apply,LinearMap.smul_apply,map_add,map_smul,Pi.smul_apply,
      Pi.add_apply,c,d,smul_eq_mul,neg_mul,← sub_eq_add_neg,sub_eq_zero]
    exact e
  have mem (z : Pairs a η J u v) :
      T z ∈ matricesInto (S := Fin 4) (coordinateHyperplane η) := by
    change c • betaRead a η z.val.1 + d • betaRead a η z.val.2 ∈ _
    exact Submodule.add_mem _ (Submodule.smul_mem _ _ (read_into a η z.val.1))
      (Submodule.smul_mem _ _ (read_into a η z.val.2))
  have lower : 9 ≤ finrank K (Pairs a η J u v) := by
    have hf : finrank K (coordinateHyperplane η) = 3 := by
      have ht := hyper_dim η fr.hη
      omega
    have hb : finrank K (B0 a η) = 12 := by rw [B0,a.finrank_betaInto,Fintype.card_fin,hf]
    have lo := pair_size (B0 a η) (word a η J u) (word a η J v)
    change 2 * finrank K (B0 a η) ≤
      finrank K (A2 a η J u v) + finrank K (Pairs a η J u v) at lo
    omega
  have kill (s : V K) (hs : ∀ z, s ᵥ* (c • firstPair a η J u v z + d • secondPair a η J u v z) = 0) :
      s = 0 := by
    by_contra hn
    apply no_broad_block _ _ _ R fr i big s hn
    intro x y hx hy
    let _ : AddCommGroup (Pairs a η J u v) := Submodule.addCommGroup
      (R := K) (M := ↥(B0 a η) × ↥(B0 a η)) _
    obtain ⟨z,hz⟩ := block_fill (Z:=↥(Pairs a η J u v)) η fr.hη T
      (pair_inj _ _ _ _ _ R fr ind c d nz) mem s hn hs lower x y hx hy
    rw [← hz,beta]
  refine ⟨c,d,?_⟩
  intro p he
  apply Subtype.ext
  apply Prod.ext
  · apply kill
    intro z
    rw [vecMul_add,vecMul_smul,vecMul_smul,p.property,
      ← smul_vecMul,← smul_vecMul,← add_vecMul,he,zero_vecMul]
  · apply kill
    intro z
    rw [vecMul_add,vecMul_smul,vecMul_smul,← p.property,
      ← smul_vecMul,← smul_vecMul,← add_vecMul,he,zero_vecMul]

end
end Square39
