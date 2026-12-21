module

public import Balance334

@[expose] public section

/-! Restrict sandwich reconstruction to alternating three-by-three
matrices followed by an arbitrary column map. -/
namespace Rank334
open MMRank Matrix Module Rank344
noncomputable section
variable {K I : Type*} [Field K] [Fintype I]

abbrev End3 (K : Type*) [Field K] := Module.End K (P K)
def altTest (D : Col K) (x : P K) : Test K :=
  (D.comp (crossProduct x)).toMatrix'

theorem alt_apply (D : Col K) (x y : P K) : altTest D x *ᵥ y = D (x ⨯₃ y) := by
  rw [altTest,LinearMap.toMatrix'_mulVec]
  rfl

theorem alt_ne (D : Col K) (hi : Function.Injective D) (x : P K) (xn : x ≠ 0) :
    altTest D x ≠ 0 := by
  intro z
  have zero : crossProduct x = 0 := by
    apply LinearMap.ext
    intro y
    apply hi
    change D (x ⨯₃ y) = D 0
    rw [← alt_apply,z,zero_mulVec,map_zero]
  have h := wedge_rank x xn
  rw [zero,LinearMap.range_zero,finrank_bot] at h
  omega

variable (a : Alg K I)

def mix (i : I) (x : P K) : Col K →ₗ[K] End3 K where
  toFun D := (rowMap D (a.V i)).comp ((crossProduct x).comp (a.U i).mulVecLin)
  map_add' := by
    intro D E
    apply LinearMap.ext
    intro y
    change a.V i *ᵥ (D _ + E _) = a.V i *ᵥ D _ + a.V i *ᵥ E _
    rw [mulVec_add]
  map_smul' := by
    intro r D
    apply LinearMap.ext
    intro y
    exact (a.V i).mulVecLin.map_smul r _

theorem mix_eval (i : I) (x : P K) (D : Col K) (y : P K) :
    mix a i x D y = a.V i *ᵥ D (x ⨯₃ (a.U i *ᵥ y)) := rfl

theorem mix_range (i : I) (x : P K) (D : Col K) :
    (mix a i x D).range ≤ (a.V i).mulVecLin.range := by
  rintro _ ⟨y,rfl⟩
  exact ⟨D (x ⨯₃ (a.U i *ᵥ y)),rfl⟩

theorem mix_sum (D : Col K) (x g y : P K) :
    ∑ i, (g ⬝ᵥ mix a i x D y) • a.W i = (g ⬝ᵥ y) • altTest D x := by
  have e := a.dual_sandwich_trace_identity (altTest D x) (vecMulVec y g)
  rw [trace_vecMulVec,dotProduct_comm] at e
  refine Eq.trans ?_ e
  apply Finset.sum_congr rfl
  intro i _
  rw [vecMulVec_mul,trace_vecMulVec,dotProduct_comm y,← dotProduct_mulVec,
    ← mulVec_mulVec,← mulVec_mulVec,alt_apply,mix_eval]

theorem mix_row [IsAlgClosed K] (L : PencilSpace K) (D : Col K) (hd : D ∈ L.space)
    (η : P K) (h : Chosen a L 3 η) :
    ∃ g : P K, g ≠ 0 ∧ g ⬝ᵥ η = 0 ∧ ∀ i x, g ⬝ᵥ mix a i x D η = 0 := by
  obtain ⟨g,gn,hg,all⟩ := pure_at a L D hd η h
  refine ⟨g,gn,hg,?_⟩
  intro i x
  obtain ⟨k,hk⟩ := all i
  change g ⬝ᵥ rowMap D (a.V i) (x ⨯₃ (a.U i *ᵥ η)) = 0
  rw [hk,dotProduct_comm,dot_cross_self,mul_zero]

end
end Rank334

#print axioms Rank334.mix_sum
#print axioms Rank334.mix_row
