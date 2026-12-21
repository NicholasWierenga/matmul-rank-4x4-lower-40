module

public import BlockCount
public import SecondCenter

@[expose] public section

/-! The pair conductor is bounded by three times the rank of any
compatible test operator. -/
namespace Five39
open Matrix Module MMRank Projection44 Rank38 Square39 Moving39 Rank344
noncomputable section
variable {K I : Type*} [Field K] [Fintype I]
variable {a : Square K I} {η : V K} {J : Chart K} {u : P3 K}

variable {r s : V K}

theorem pair_upper (prep : Prepared a η) (sn : s ≠ 0) (unit : ∀ i, words a η r i ≠ 0)
    {T : End K (V K)} (h : OnPair a η r s T) :
    finrank K (pairZ a η r s) ≤ finrank K T.range * 3 := by
  let F := ((block a η).flip s).domRestrict (pairZ a η r s)
  have inj : Function.Injective F := by
    intro x y e
    apply sub_eq_zero.mp
    have eq : F (x-y) = 0 := by rw [map_sub,e,sub_self]
    obtain ⟨hx,hy⟩ := (plane_mem _ _ _ _).mp (x-y).property
    exact Subtype.ext (two_recover prep sn unit _ hx hy eq)
  have into (z) : F z ∈ matricesInto (S:=Fin 4) (coordinateHyperplane η) :=
    (recover_block ((plane_mem _ _ _ _).mp z.property).2).2
  have kill (z) (p : V K) (hp : p ∈ T.ker) : p ᵥ* F z = 0 := by
    obtain ⟨hx,hy⟩ := (plane_mem _ _ _ _).mp z.property
    change p ᵥ* block a η z.val s = 0
    rw [← h _ hx hy,LinearMap.mem_ker.mp hp,zero_vecMul]
  have cap := image_bound (Z:=pairZ a η r s) prep.hη F inj into T.ker kill
  have hi := T.finrank_range_add_finrank_ker
  rw [show finrank K (V K) = 4 by simp [V]] at hi
  omega

end
end Five39
