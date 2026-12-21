module

public import ThreeLabels
public import AnswerBound

@[expose] public section

/-! Membership in a one-dimensional component is detected by
the possible pairs of coordinates. -/
namespace High39.Last
open Matrix Module MMRank Projection44 Rank38 Square39 Moving39 Rank344 Five39 High39.Growth
noncomputable section
variable {K I : Type*} [Field K] [Fintype I]
variable {a : Square K I} {η : V K} {J : Chart K} {u : P3 K}
variable {S : Set (V K)} {f g r s : V K}
variable {v : V K}

variable {E L : Submodule K (I → K)} {y : I → K}

def Matches (E : Submodule K (I → K)) (y : I → K) : Prop :=
  ∀ i j, ∃ x ∈ E, x i = y i ∧ x j = y j

theorem same_in_line (d : finrank K L ≤ 1) {x z : I → K} (hx : x ∈ L) (hz : z ∈ L)
    (i : I) (xn : x i ≠ 0) (eq : z i = x i) : z = x := by
  have nz : x ≠ 0 := fun h => xn (congrFun h i)
  have sub : Submodule.span K {x} ≤ L := (Submodule.span_singleton_le_iff_mem _ _).mpr hx
  obtain ⟨c,rfl⟩ := Submodule.mem_span_singleton.mp
    ((Submodule.eq_of_le_of_finrank_le sub (d.trans_eq (finrank_span_singleton nz).symm)).ge hz)
  change c * x i = x i at eq
  have e : c = 1 := mul_right_cancel₀ xn (eq.trans (one_mul _).symm)
  rw [e,one_smul]

theorem Matches.component (agree : Matches E y) (i : I)
    (small : finrank K (coordinateSection K E (coordinateComponent E i)) ≤ 1) :
    coordinateProjection K (coordinateComponent E i) y ∈ E := by
  classical
  let G := coordinateComponent E i
  let P := coordinateProjection K G
  let D := coordinateSection K E G
  have part (j k : I) : ∃ x ∈ D, x j = P y j ∧ x k = P y k := by
    obtain ⟨z,hz,hj,hk⟩ := agree j k
    have inD : P z ∈ D := by
      unfold D
      rw [← coordinateProjection_map_eq_section E G (coordinateComponent_stable E i)]
      exact ⟨z,hz,rfl⟩
    refine ⟨P z,inD,?_,?_⟩
    · by_cases h : j ∈ G <;> simp [P,h,hj]
    by_cases h : k ∈ G <;> simp [P,h,hk]
  by_cases empty : P y = 0
  · exact empty ▸ (show (0 : I → K) ∈ E from E.zero_mem)
  obtain ⟨j,hj⟩ := Function.ne_iff.mp empty
  obtain ⟨x,hx,eq,_⟩ := part j j
  have e : P y = x := by
    funext k
    obtain ⟨z,hz,ej,ek⟩ := part j k
    have same := same_in_line small hx hz j (fun h => hj (eq.symm.trans h)) (ej.trans eq.symm)
    exact ek.symm.trans (congrFun same k)
  change P y ∈ E
  exact e.symm ▸ (mem_coordinateSection.mp hx).1

theorem Matches.contribution (agree : Matches E y) (sub : E ≤ L)
    (small : ∀ i, finrank K (coordinateSection K E (coordinateComponent E i)) ≤ 1 ∨
      ∀ j ∈ coordinateComponent E i, words a η r j = 0) :
    answer a η r y ∈ L.map (answer a η r) := by
  classical
  let C := Set.range (coordinateComponent E)
  let _ : Fintype C := Fintype.ofFinite C
  have sum : (∑ c : C, coordinateProjection K c.val y) = y :=
    sum_coordinateProjection_eq (fun c : C => c.val) (coordinateBlocks_pairwise_disjoint E)
      (fun i => ⟨⟨_,i,rfl⟩,mem_coordinateComponent_self E i⟩) y
  rw [← sum,map_sum]
  apply Submodule.sum_mem
  rintro ⟨_,i,rfl⟩ _
  rcases small i with low|dead
  · exact ⟨_,sub (agree.component i low),rfl⟩
  have z : words a η r * coordinateProjection K (coordinateComponent E i) y = 0 := by
    funext j
    by_cases hj : j ∈ coordinateComponent E i
    · simp [dead j hj]
    simp [hj]
  change gammaOut a (words a η r * coordinateProjection K (coordinateComponent E i) y) ∈ _
  rw [z,map_zero]
  exact Submodule.zero_mem _

end
end High39.Last
