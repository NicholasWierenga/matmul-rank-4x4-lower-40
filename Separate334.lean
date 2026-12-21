module

public import Position334

@[expose] public section

/-! Any one of three last directions can be separated by a single
column. Off the eighteen atom labels there are only eight equations
on the nine-dimensional first input. -/
namespace Rank334.Six
open MMRank Matrix Module Rank344
open scoped Classical
noncomputable section
variable {K I : Type*} [Field K] [Fintype I]
variable {a : Alg K I} (s : Six a)

def Covers (A : Matrix (Fin 3) (Fin 3) K) : Prop :=
  ∀ l, a.toCoefficients.alpha A l ≠ 0 → ∃ i, l ∈ s.supp i

theorem covered (hr : Fintype.card I = 26) :
    ∃ A, s.Covers A ∧ ∃ l, a.toCoefficients.alpha A l ≠ 0 := by
  obtain ⟨G,hG,mem,_⟩ := ExactAlgorithm.PhysicalAtom.union_rank_one s.t s.inj
  change G.card = 18 at hG
  let F : Matrix (Fin 3) (Fin 3) K →ₗ[K] (↥(Gᶜ : Finset I) → K) :=
    LinearMap.pi fun l => (LinearMap.proj l.val).comp a.toCoefficients.alpha
  have ne : F.ker ≠ ⊥ := by
    apply LinearMap.ker_ne_bot_of_finrank_lt
    rw [Module.finrank_fintype_fun_eq_card,Fintype.card_coe,Finset.card_compl,hr,hG]
    simp [Module.finrank_matrix]
  obtain ⟨A,hA,an⟩ := F.ker.ne_bot_iff.mp ne
  refine ⟨A,?_,?_⟩
  · intro l hl
    apply (mem l).mp
    by_contra out
    exact hl (congrFun (LinearMap.mem_ker.mp hA) ⟨l,Finset.mem_compl.mpr out⟩)
  by_contra! h
  exact an (a.alpha_injective (by rw [map_zero];exact funext h))

theorem separate [IsAlgClosed K] (hr : Fintype.card I = 26)
    (T : Finset J) (size : T.card = 3) (i : J) (hi : i ∈ T) :
    ∃ y : S K, s.b i ⬝ᵥ y ≠ 0 ∧ ∀ j ∈ T, j ≠ i → s.b j ⬝ᵥ y = 0 := by
  let r (j : ↥(T.erase i)) := s.b j.val
  let L := Submodule.span K (Set.range r)
  have lo : finrank K L ≤ 2 := by
    rw [show L = Submodule.span K (Set.range r) from rfl,← Fintype.range_linearCombination]
    exact LinearMap.finrank_range_le _ |>.trans_eq (by
      rw [Module.finrank_fintype_fun_eq_card,Fintype.card_coe,Finset.card_erase_of_mem hi,size])
  have mem (j : J) (hj : j ∈ T) (ne : j ≠ i) : s.b j ∈ L :=
    Submodule.subset_span ⟨⟨j,Finset.mem_erase.mpr ⟨ne,hj⟩⟩,rfl⟩
  have out : s.b i ∉ L := by
    intro h
    have n := s.plane hr L lo T (fun j hj => by
      by_cases e : j = i
      · exact e.symm ▸ h
      exact mem j hj e)
    omega
  obtain ⟨f,fn,fm⟩ := Submodule.exists_le_ker_of_notMem out
  let y := (dotProductEquiv K (Fin 4)).symm f
  have eq (x : S K) : x ⬝ᵥ y = f x :=
    (dotProduct_comm x y).trans (DFunLike.congr_fun ((dotProductEquiv K (Fin 4)).apply_symm_apply f) x)
  exact ⟨y,by rw [eq];exact fn,fun j hj ne => (eq _).trans (LinearMap.mem_ker.mp (fm (mem j hj ne)))⟩

end
end Rank334.Six

#print axioms Rank334.Six.covered
#print axioms Rank334.Six.separate
