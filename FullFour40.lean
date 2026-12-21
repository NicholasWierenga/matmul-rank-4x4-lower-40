module

public import CollapseSeven40
public import MixedSeven40

@[expose] public section

/-! Exclusion of the final jump from three full words to four projected words. Hence all four words are full. -/
namespace Length39.Four
open Matrix Module MMRank Projection44 Rank38 Square39 Moving39 Rank344 Five39 High39
open High39.Last High39.Growth
noncomputable section
variable {K I : Type*} [Field K] [Fintype I]
variable {a : Square K I} {η : V K} {S : Set (V K)} {f g r s v : V K}


open Length39.DoubleColumn Length39.Projected

theorem JumpSet.impossible [CharZero K] [IsAlgClosed K] (A : JumpSet a η S)
    (rect : RectBound K 3 33) : False := by
  obtain ⟨G⟩ := A.gap rect
  obtain ⟨f,_,E⟩ := A.dense rect Set.univ (by intro x hx y;simp) Set.univ_nonempty
  have hd := (E.size G).1
  have hη := A.data.win.prep.hη
  obtain ⟨θ,ht,out,sel⟩ := select_inside a hη hd
  let L := pairTarget a η θ ⊔ Submodule.span K {normalized G}
  have small : finrank K L ≤ 9 := by
    have d : finrank K (pairTarget a η θ) = 8 := by
      rw [pairTarget,a.finrank_betaInto,Fintype.card_fin,pairRows_dim hη out]
    have le := Submodule.finrank_sup_add_finrank_inf_eq (pairTarget a η θ)
      (Submodule.span K {normalized G})
    have tiny : finrank K (Submodule.span K {normalized G}) ≤ 1 :=
      finrank_span_le_card ({normalized G} : Set (I → K))
    exact (Nat.le_add_right _ _).trans (le.le.trans ((Nat.add_le_add d.le tiny)))
  have base : L ⊓ G.σ.ker ≤ B0 a η := by
    intro z hz
    obtain ⟨w,hw,p,hp,e⟩ := Submodule.mem_sup.mp hz.1
    obtain ⟨c,rfl⟩ := Submodule.mem_span_singleton.mp hp
    have sub : w ∈ B0 a η := by
      obtain ⟨B,hB,rfl⟩ := hw
      refine ⟨B,(mem_matricesInto _ _).mpr ?_,rfl⟩
      exact fun _ h => ((mem_matricesInto _ _).mp hB h).1
    have one : G.σ (normalized G) = 1 := by
      have h := LinearMap.mem_ker.mp (G.zero (normalized_eq G))
      rw [map_sub,G.one] at h
      exact (sub_eq_zero.mp h).symm
    have zero := LinearMap.mem_ker.mp hz.2
    rw [← e,map_add,map_smul,LinearMap.mem_ker.mp (G.zero sub),one,smul_eq_mul,
      zero_add,mul_one] at zero
    rwa [← e,zero,zero_smul,add_zero]
  exact collapse A.data.win.prep hd (show η ∈ axes G from G.on_eta) out sel G
    (A.mixed_big rect G ht) (mixed_product G ht) small base

theorem full_four [CharZero K] [IsAlgClosed K] (A : Data a η S 4)
    (rect : RectBound K 3 33) : finrank K (fullZ a η) = 4 := by
  have low := full_three A rect
  have high := A.possible.full
  by_contra bad
  obtain ⟨T,B⟩ := reduce_set A (by omega)
  exact B.impossible rect

end
end Length39.Four

#print axioms Length39.Four.full_four
