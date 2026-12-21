module

public import OneLabels40

@[expose] public section

namespace Length39.Four.Relations.Global
open Matrix Module MMRank Projection44 Rank38 Square39 Moving39 Rank344 Five39 High39
open High39.Last High39.Growth
noncomputable section
open scoped Classical
variable {K I : Type*} [Field K] [Fintype I]
variable {a : Square K I} {η p s : V K} {S : Set (V K)}

/-- Apply the two-code inequality with the whole annihilator as second code.
The dual growth estimate measures how much larger the base product can be. -/
theorem refined (M N B : Submodule K (I → K)) (one : 1 ∈ M) (three : finrank K M = 3)
    (size : finrank K N = 16) (inc : B ≤ coordinateOrthogonal (M * N)) :
    48 ≤ finrank K (conductor N M) + 2 * finrank K (M * N) ∧
    96 + finrank K (M * B) ≤
      2 * finrank K (conductor N M) + 3 * finrank K (M * N) + Fintype.card I := by
  let U := coordinateOrthogonal (M * N)
  have sharp := two_conductor_dimension_sum_bound M N U one three le_rfl
  have l := Submodule.finrank_mono (conductor_le_of_one_mem U M one)
  have orth (L : Submodule K (I → K)) : finrank K (coordinateOrthogonal L) + finrank K L = Fintype.card I :=
    (congrArg (· + finrank K L) (finrank_coordinateOrthogonal L)).trans
      (Nat.sub_add_cancel (L.finrank_le.trans_eq (finrank_pi K)))
  have n : finrank K U + finrank K (M * N) = Fintype.card I := orth _
  -- Apply the same inequality to the dual space with its full annihilator.
  have ge : 3 * finrank K (coordinateOrthogonal U) ≤
      finrank K (coordinateOrthogonal (M * U)) + 2 * finrank K (M * coordinateOrthogonal U) := by
    let D := coordinateOrthogonal (M * coordinateOrthogonal U)
    have pair := two_conductor_dimension_sum_bound M (coordinateOrthogonal U) D one three le_rfl
    have small := Submodule.finrank_mono (conductor_le_of_one_mem D M one)
    have card : finrank K D + finrank K (M * coordinateOrthogonal U) = Fintype.card I := orth _
    rw [coordinateOrthogonal_mul M U]
    omega
  have co := orth (M * coordinateOrthogonal U)
  rw [coordinateOrthogonal_mul, coordinateOrthogonal_involutive] at co
  have hi := orth (M * U)
  have hu := orth U
  have sub : M * B ≤ M * U := Submodule.mul_le.mpr fun _ hx _ hy =>
    Submodule.mul_mem_mul hx (inc hy)
  have upper := Submodule.finrank_mono sub
  omega

theorem normalize (M N B : Submodule K (I → K)) (c : I → Kˣ) (mem : (fun i => (c i).val) ∈ M)
    (three : finrank K M = 3) (size : finrank K N = 16) (inc : B ≤ coordinateOrthogonal (M * N)) :
    48 ≤ finrank K (conductor N M) + 2 * finrank K (M * N) ∧
    96 + finrank K (M * B) ≤
      2 * finrank K (conductor N M) + 3 * finrank K (M * N) + Fintype.card I := by
  let F := coordinateScale c
  let X := M.map F.symm.toLinearMap
  let Y := N.map F.toLinearMap
  have one : 1 ∈ X := ⟨F 1,by
    rw [show F 1 = fun i => (c i).val from by funext i;change (c i).val * 1 = _;rw [mul_one]]
    exact mem,F.symm_apply_apply _⟩
  have rule (m n : I → K) : F.symm m * F n = m * n := by
    apply F.injective
    rw [← show F (F.symm m) * F n = F (F.symm m * F n) from coordinateScale_mul c _ _,
      F.apply_symm_apply,mul_comm m,show F n * m = F (n*m) from coordinateScale_mul c _ _,mul_comm n]
  have fixed : X * Y = M * N := by
    apply le_antisymm
    · apply Submodule.mul_le.mpr
      rintro _ ⟨m,hm,rfl⟩ _ ⟨n,hn,rfl⟩
      change F.symm m * F n ∈ _
      rw [rule]
      exact Submodule.mul_mem_mul hm hn
    apply Submodule.mul_le.mpr
    intro m hm n hn
    rw [← rule]
    exact Submodule.mul_mem_mul ⟨_,hm,rfl⟩ ⟨_,hn,rfl⟩
  have con : conductor Y X = (conductor N M).map (Small.twoScales c).toLinearMap := by
    ext w
    obtain ⟨x,rfl⟩ := (Small.twoScales c).surjective w
    rw [mem_conductor]
    constructor
    · intro hw
      refine ⟨x,mem_conductor.mpr ?_,rfl⟩
      intro m hm
      have h := hw (F.symm m) ⟨_,hm,rfl⟩
      rw [show F.symm m * Small.twoScales c x = F (m*x) from Small.scaled_mul c m x] at h
      obtain ⟨z,hz,e⟩ := h
      exact F.injective e ▸ hz
    · rintro ⟨z,hz,e⟩ _ ⟨m,hm,rfl⟩
      have : z = x := (Small.twoScales c).injective e
      subst z
      exact ⟨_,mem_conductor.mp hz _ hm,(Small.scaled_mul c m x).symm⟩
  have shift : (M * B).map F.symm.toLinearMap ≤ X * B := by
    rintro _ ⟨z,hz,rfl⟩
    change F.symm z ∈ _
    refine Submodule.mul_induction_on (C:=fun z => F.symm z ∈ X * B) hz ?_ ?_
    · intro m hm b hb
      rw [show F.symm (m*b) = F.symm m * b by
        apply F.injective
        rw [F.apply_symm_apply,← show F (F.symm m)*b = F (F.symm m * b) from coordinateScale_mul c _ _,
          F.apply_symm_apply]]
      exact Submodule.mul_mem_mul ⟨_,hm,rfl⟩ hb
    · intro x y hx hy; rw [map_add]; exact Submodule.add_mem _ hx hy
  have lo := Submodule.finrank_mono shift
  rw [LinearEquiv.finrank_map_eq] at lo
  have ans := refined X Y B one ((F.symm.finrank_map_eq _).trans three)
    ((F.finrank_map_eq _).trans size) (by rw [fixed]; exact inc)
  rw [con,LinearEquiv.finrank_map_eq,fixed] at ans
  exact ⟨ans.1,(Nat.add_le_add_left lo _).trans ans.2⟩

end
end Length39.Four.Relations.Global

#print axioms Length39.Four.Relations.Global.normalize
