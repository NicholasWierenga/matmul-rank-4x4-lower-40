module

public import Collision39
public import Projection39

@[expose] public section

/-! A saturated product with growth at most one cannot equal
the whole lifted space when all output readings vanish. -/
namespace Length39
open Matrix Module MMRank Projection44 Rank38 Square39 Moving39 Rank344 Five39 High39
noncomputable section
variable {K I : Type*} [Field K] [Fintype I]
variable {a : Square K I} {η : V K} {J : Chart K} {u : P3 K}
variable {S : Set (V K)} {f g r s : V K}
variable {R : Test K} {n : ℕ}
open High39.Last High39.Growth
variable {v : V K}


theorem quiet_not_full [Infinite K] (prep : Prepared a η) (hr : Fintype.card I = 39)
    (tr : Triples a η) (L : Submodule K (I → K)) (base : B0 a η ≤ L)
    (near : finrank K L ≤ finrank K (conductor L (Rank344.M a η)) + 1)
    (empty : L ≤ quiet a η)
    (eq : Rank344.M a η * conductor L (Rank344.M a η) = L) : False := by
  classical
  have live (i : I) : active L i := by
    obtain ⟨x,hx,xi⟩ := all_active prep i
    exact ⟨x,base hx,xi⟩
  obtain ⟨f,fn,axis⟩ := quiet_axis prep hr empty live
  obtain ⟨r,rn,fr,parts⟩ := exception (N:=L) prep hr fn (by rw [eq];exact near)
  rw [eq] at parts
  let C := Set.range (coordinateComponent L)
  let _ : Fintype C := Fintype.ofFinite C
  let y := a.toCoefficients.beta (1 : M4 K)
  have sum : (∑ c : C, coordinateProjection K c.val y) = y :=
    sum_coordinateProjection_eq (fun c : C => c.val) (coordinateBlocks_pairwise_disjoint L)
      (fun i => ⟨⟨_,i,rfl⟩,mem_coordinateComponent_self L i⟩) y
  have vanish : answer a η r y = 0 := by
    rw [← sum,map_sum]
    apply Finset.sum_eq_zero
    rintro ⟨_,i,rfl⟩ _
    let G := coordinateComponent L i
    have cases : G.ncard ≤ 3 ∨ ∀ j ∈ G, words a η r j = 0 := by
      rcases parts i with hi|hi
      · by_cases few : G.ncard ≤ 3
        · exact Or.inl few
        exact Or.inr (axis i hi (Nat.lt_of_not_ge few) r fr)
      exact Or.inr hi
    rcases cases with few|away
    · obtain ⟨x,hx,e⟩ := project_beta tr base G (Or.inr few) 1
      change answer a η r (coordinateProjection K G (a.toCoefficients.beta 1)) = 0
      rw [← e]
      exact quiet_iff.mp (empty (coordinateComponent_stable L i x hx)) r
    have z : words a η r * coordinateProjection K G y = 0 := by
      funext j
      by_cases hj : j ∈ G
      · simp [away j hj]
      simp [hj]
    change gammaOut a (words a η r * coordinateProjection K G y) = 0
    rw [z,map_zero]
  change gammaOut a (a.toCoefficients.alpha (vecMulVec η r) * a.toCoefficients.beta 1) = 0 at vanish
  rw [gammaOut_mul,Matrix.one_mul] at vanish
  exact rn (((outerProduct_eq_zero_iff η r).mp vanish).resolve_left prep.hη)

end
end Length39
