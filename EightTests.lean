module

public import TestNine
public import PairFamily

@[expose] public section

/-! A single subspace of codimension at most one works on every
row in the rank-two layer. -/
namespace Five39
open Matrix Module MMRank Projection44 Rank38 Square39 Moving39 Rank344
noncomputable section
variable {K I : Type*} [Field K] [Fintype I]
variable {a : Square K I} {η : V K} {J : Chart K} {u : P3 K}
variable {S : Set (V K)} {f g r s : V K}
variable {U : Set (V K)} {z : V K}
namespace TripleRead
variable (T : TripleRead a η r S)

variable [IsAlgClosed K]
theorem eight (W : Submodule K (V K)) (dw : finrank K W = 3)
    (layer : ∀ v ∈ W, v ≠ 0 → (T.Q v).range = T.d.range) :
    ∃ G : Submodule K (InputSpace η), 8 ≤ finrank K G ∧
      ∀ v ∈ W, ∀ i : I, words a η v i = 0 → ∀ B ∈ G,
        a.toCoefficients.beta (T.matrixAt v B) i = 0 := by
  have zn (B : InputSpace η) (i : I) :
      a.toCoefficients.beta (T.matrixAt 0 B) i = 0 := by
    rw [map_zero,LinearMap.zero_apply,map_zero,Pi.zero_apply]
  by_cases h : 5 ≤ finrank K (fullZ a η)
  · obtain ⟨H,e,sub⟩ := T.full_family
    have ne : W ≠ ⊥ := fun he => by rw [he,finrank_bot] at dw;contradiction
    obtain ⟨v,hv,vn⟩ := W.ne_bot_iff.mp ne
    have sz := T.cut_bound vn (layer _ hv vn) H (sub v)
    refine ⟨H ⊔ T.cut.ker,by omega,?_⟩
    intro w hw i hi B hb
    by_cases wn : w = 0
    · rw [wn];exact zn _ _
    exact T.inactive_at (layer _ hw wn) (sub w) _ hi _ hb
  refine ⟨⊤,by rw [finrank_top,T.nine];decide,?_⟩
  intro v hv i hi B hb
  by_cases vn : v = 0
  · rw [vn];exact zn _ _
  have eq := layer v hv vn
  have s := T.six_tests (by omega) v
  have sz := T.cut_bound vn eq (T.compatibilityRow v).ker le_rfl
  let H := (T.compatibilityRow v).ker ⊔ T.cut.ker
  have ff : H = ⊤ := by
    refine Submodule.eq_top_of_finrank_eq (K:=K) (V:=InputSpace η) (S:=H) ?_
    refine le_antisymm (Submodule.finrank_le H) ?_
    rw [T.nine]
    unfold H
    omega
  exact T.inactive_at eq (H:=(T.compatibilityRow v).ker) le_rfl _ hi _ (ff.ge hb)

end TripleRead
end
end Five39

#print axioms Five39.TripleRead.eight
