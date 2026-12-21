module

public import Projection39
public import Masked39

@[expose] public section

/-! Expansion by all live second tests doubles the dimension
at most, provided each large class has at most four labels. -/
namespace Length39
open Matrix Module MMRank Projection44 Rank38 Square39 Moving39 Rank344 Five39 High39
noncomputable section
variable {K I : Type*} [Field K] [Fintype I]
variable {a : Square K I} {η : V K} {J : Chart K} {u : P3 K}
variable {S : Set (V K)} {f g r s : V K}
variable {R : Test K} {n : ℕ}
open High39.Last High39.Growth
variable {v : V K}


open scoped Classical
variable {E L : Submodule K (I → K)}

theorem part_cap (tr : Triples a η) (base : B0 a η ≤ L)
    (sub : E ≤ L) (near : finrank K L ≤ finrank K E + 1) (i : I)
    (same : High39.Last.Class a η (coordinateComponent E i))
    (few : 2 ≤ finrank K (coordinateSection K E (coordinateComponent E i)) →
      (coordinateComponent E i).ncard ≤ 4) :
    finrank K ((enlarged a η E).map (coordinateProjection K (coordinateComponent E i))) ≤
      2 * finrank K (coordinateSection K E (coordinateComponent E i)) := by
  let G := coordinateComponent E i
  let P := coordinateProjection K G
  let A := E.map P
  let T := enlarged a η E
  have eq : A = coordinateSection K E G :=
    coordinateProjection_map_eq_section E _ (coordinateComponent_stable E i)
  change finrank K (T.map P) ≤ 2 * finrank K (coordinateSection K E G)
  rw [← eq]
  by_cases zero : A = ⊥
  · have off (j : I) (hj : j ∈ G) : ¬ active E j := by
      rintro ⟨y,hy,yn⟩
      have e : P y = 0 := zero.le ⟨_,hy,rfl⟩
      exact yn (by simpa [P,hj] using congrFun e j)
    have vanish : T ≤ P.ker := by
      apply sup_le
      · exact fun y hy => zero.le ⟨_,hy,rfl⟩
      apply Submodule.mul_le.mpr
      intro m hm y hy
      apply LinearMap.mem_ker.mpr
      funext j
      by_cases hj : j ∈ G
      · simp [P,hj,(mem_coordinateSection.mp hy).2 j (off j hj)]
      simp [P,hj]
    have e : T.map P = ⊥ := by
      apply eq_bot_iff.mpr
      rintro _ ⟨y,hy,rfl⟩
      exact vanish hy
    rw [e,finrank_bot];exact Nat.zero_le _
  by_cases two : 2 ≤ finrank K A
  · have h := few (by rw [← eq];exact two)
    have upper : T.map P ≤ P.range := by rintro _ ⟨x,_,rfl⟩;exact ⟨x,rfl⟩
    exact (Submodule.finrank_mono upper).trans ((projection_size G).trans
      (h.trans (Nat.mul_le_mul_left 2 two)))
  have d : finrank K A = 1 := by
    have pos := Submodule.one_le_finrank_iff.mpr zero
    omega
  have lim : finrank K (L.map P) ≤ 2 := (window_cap sub near P).trans (show finrank K A + 1 ≤ 2 by rw [d])
  have cap : T ≤ (L.map P).comap P := by
    apply sup_le
    · exact fun y hy => ⟨_,sub hy,rfl⟩
    apply Submodule.mul_le.mpr
    intro m hm y hy
    obtain ⟨B,hB⟩ := (mem_coordinateSection.mp hy).1
    have e : P (m*y) = m i • P y := by
      funext j
      by_cases hj : j ∈ G
      · simp [P,hj,same j hj i (mem_coordinateComponent_self E i) _ hm]
      simp [P,hj]
    change P (m*y) ∈ L.map P
    rw [e,← hB]
    exact Submodule.smul_mem _ _ (project_beta tr base _ (Or.inl lim) B)
  rw [d]
  have h : T.map P ≤ L.map P := by rintro _ ⟨z,hz,rfl⟩;exact cap hz
  exact (Submodule.finrank_mono h).trans lim

end
end Length39
