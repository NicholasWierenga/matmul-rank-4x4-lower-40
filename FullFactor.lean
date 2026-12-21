module

public import SingleDirection

@[expose] public section

/-! A common invertible factor for all matrices of the full
second conductor. -/
namespace Moving39
open Matrix Module MMRank Projection44 Rank38 Square39
noncomputable section
variable {K I : Type*} [Field K] [Fintype I]
variable (a : Square K I) (η : V K)


def responseRow (u s : V K) : fullZ a η →ₗ[K] coordinateHyperplane η :=
  (response a η u s).codRestrict _ (fun z =>
    (mem_matricesInto _ _).mp (realize_mem a η z u) ⟨s,rfl⟩)

structure Factor where
  D : End K (V K)
  col : fullColumn a η D
  inv : Function.Injective D
  row : fullZ a η →ₗ[K] coordinateHyperplane η
  inj : Function.Injective row
  eq : ∀ z : fullZ a η, ∀ u : V K, realize a η z u = vecMulVec (D u) (row z).val

variable {a η} {S : Set (V K)}

theorem Factor.size (F : Factor a η) (hn : η ≠ 0) : finrank K (fullZ a η) ≤ 3 := by
  have h := LinearMap.finrank_le_finrank_of_injective F.inj
  have dim := hyper_dim η hn
  omega

namespace Window
variable (G : Window a η S 4)
include G

theorem factor [IsAlgClosed K] (hr : Fintype.card I = 38) (pos : fullZ a η ≠ ⊥) :
    Nonempty (Factor a η) := by
  obtain ⟨D,d,dn⟩ := some_column a η G.prep pos
  have inj := G.invertible hr D d dn
  obtain ⟨r,rn⟩ := exists_ne (0 : V K)
  obtain ⟨s,hs⟩ := exists_dotProduct_eq_one _ (show D r ≠ 0 from
    fun h => rn (inj (h.trans (map_zero _).symm)))
  let T := responseRow a η r s
  have eq (z : fullZ a η) (u : V K) : realize a η z u = vecMulVec (D u) (T z).val := by
    apply Rank38.matrix_ext
    intro x
    obtain ⟨c,hc⟩ := G.proportional hr _ _ (actual_column a η z x) d dn
    have act (w : V K) : realize a η z w *ᵥ x = c • D w := DFunLike.congr_fun hc w
    have e : (T z).val ⬝ᵥ x = c := by
      change (s ᵥ* realize a η z r) ⬝ᵥ x = c
      rw [← dotProduct_mulVec,act,dotProduct_smul,hs,smul_eq_mul,mul_one]
    rw [act,vecMulVec_mulVec,op_smul_eq_smul,e]
  refine ⟨⟨D,d,inj,T,?_,eq⟩⟩
  apply LinearMap.ker_eq_bot.mp
  apply LinearMap.ker_eq_bot'.mpr
  intro z hz
  apply realize_faithful _ _ G.prep z
  intro x
  apply LinearMap.ext
  intro v
  change realize a η z v *ᵥ x = 0
  rw [eq,hz,Submodule.coe_zero,vecMulVec_zero,zero_mulVec]

theorem cap [IsAlgClosed K] (hr : Fintype.card I = 38) : finrank K (fullZ a η) ≤ 3 := by
  by_cases h : fullZ a η = ⊥
  · rw [h,finrank_bot];decide
  obtain ⟨F⟩ := G.factor hr h
  exact F.size G.prep.hη

end Window
end
end Moving39

#print axioms Moving39.Window.cap
