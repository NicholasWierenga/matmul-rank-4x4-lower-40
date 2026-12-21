module

public import NoFive344

@[expose] public section

/-! A reading of rank one on a generic column hyperplane has the
same image on the whole space. The rank on each single row is at most two. -/
namespace Rect33
open Matrix Module MMRank Projection44 Rank344 Rank39
noncomputable section
variable {K I : Type*} [Field K] [Fintype I]
variable {X : Type*} [AddCommGroup X] [Module K X]
    (f : Left (K:=K) →ₗ[K] X) (η : V K)

theorem pair_lift (good : genericReading f η) (hn : η ≠ 0)
    (d : finrank K (f.domRestrict (rowHyper η)).range ≤ 1)
    (i : Fin 3) (u : V K) :
    ∃ B ∈ rowHyper η, f B = rowOn f i u := by
  let g := rowOn f i
  let H := coordinateHyperplane η
  have sub : H.map g ≤ (f.domRestrict (rowHyper η)).range := by
    rintro _ ⟨v,hv,rfl⟩
    have mem : vecMulVec (Pi.single i 1) v ∈ rowHyper η := by
      apply (mem_matricesInto _ _).mpr
      rintro _ ⟨x,rfl⟩
      rw [vecMulLinear_apply,vecMul_vecMulVec]
      exact H.smul_mem _ hv
    exact ⟨⟨_,mem⟩,rfl⟩
  have low := (Submodule.finrank_mono sub).trans d
  have cap : finrank K g.range ≤ 2 := by
    have B := finrank_range_add_le_of_injective g H.subtype H.subtype_injective
    rw [LinearMap.range_comp,Submodule.range_subtype,
      show finrank K (V K) = 4 by simp [V]] at B
    have h : finrank K H + 1 = 4 := hyper_dim η hn
    omega
  have dim := g.finrank_range_add_finrank_ker
  rw [show finrank K (V K) = 4 by simp [V]] at dim
  obtain ⟨x,hx,xn⟩ := g.ker.ne_bot_iff.mp
    (Submodule.one_le_finrank_iff.mp (show 1 ≤ finrank K g.ker by omega))
  have ex : ∃ w ∈ g.ker, w ⬝ᵥ η ≠ 0 := by
    by_contra! no
    obtain ⟨y,hy⟩ := exists_dotProduct_eq_one x xn
    have hz : x ⬝ᵥ y = 0 := good i no y x hx
    exact zero_ne_one (hz.symm.trans ((dotProduct_comm _ _).trans hy))
  obtain ⟨w,hw,wn⟩ := ex
  let t := (u ⬝ᵥ η) / (w ⬝ᵥ η)
  let v := u - t • w
  have zero : v ⬝ᵥ η = 0 := by
    unfold v t
    rw [sub_dotProduct,smul_dotProduct,smul_eq_mul,div_mul_cancel₀ _ wn,sub_self]
  refine ⟨vecMulVec (Pi.single i 1) v,?_,?_⟩
  · apply (mem_matricesInto _ _).mpr
    rintro _ ⟨x,rfl⟩
    change η ⬝ᵥ (x ᵥ* vecMulVec _ v) = 0
    rw [vecMul_vecMulVec,dotProduct_smul,dotProduct_comm η v,zero,smul_zero]
  change g v = g u
  rw [show v = u - t • w from rfl,map_sub,map_smul,LinearMap.mem_ker.mp hw,smul_zero,sub_zero]

theorem pair_preserved (good : genericReading f η) (hn : η ≠ 0)
    (d : finrank K (f.domRestrict (rowHyper η)).range ≤ 1) :
    (f.domRestrict (rowHyper η)).range = f.range := by
  rw [LinearMap.range_domRestrict]
  refine le_antisymm ?_ ?_
  · rintro _ ⟨B,_,rfl⟩
    exact ⟨_,rfl⟩
  rintro _ ⟨B,rfl⟩
  rw [row_sum B,map_sum]
  apply Submodule.sum_mem
  intro i _
  exact pair_lift f η good hn d i (B i)

end
end Rect33

#print axioms Rect33.pair_preserved

