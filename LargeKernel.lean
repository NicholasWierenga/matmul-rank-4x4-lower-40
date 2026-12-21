module

public import Coupled
public import RankOneImage

@[expose] public section

/-! If three independent first tests vanish on a row, then on its
blocked plane the entire second family has image on one fixed line. -/
namespace Square39
open MMRank Module Projection44 Rank344 Rank38
noncomputable section
variable {K X U S F Z : Type*} [Field K]
  [AddCommGroup X] [Module K X] [FiniteDimensional K X]
  [AddCommGroup U] [Module K U] [FiniteDimensional K U]
  [AddCommGroup S] [Module K S] [FiniteDimensional K S]
  [AddCommGroup F] [Module K F] [AddCommGroup Z] [Module K Z]
variable (B : Z →ₗ[K] U →ₗ[K] S →ₗ[K] F) (M : U →ₗ[K] X →ₗ[K] S)

namespace Coupled
variable (m : Coupled B M)
include m

omit [FiniteDimensional K U] in
theorem intersection (u : U) (hu : u ≠ 0) (h : 3 ≤ finrank K (M u).ker) (v : U) :
    ∃ s ∈ blocked B u, s ∈ blocked B v ∧ s ≠ 0 := by
  let X₀ := (M u).ker
  let T := (M v).domRestrict X₀
  have sub : T.range ≤ blocked B u := by
    rintro _ ⟨x,rfl⟩
    exact range_blocked (m.joint x.val) x.property ⟨v,rfl⟩
  have dim := (Submodule.finrank_mono sub).trans (m.cap u hu)
  have ht := T.finrank_range_add_finrank_ker
  have nz : T.ker ≠ ⊥ := by
    intro e
    rw [e,finrank_bot] at ht
    change 3 ≤ finrank K X₀ at h
    omega
  obtain ⟨x,hx,xn⟩ := T.ker.ne_bot_iff.mp nz
  have ne : M.flip x.val ≠ 0 := fun e => xn (Subtype.ext (m.inj (e.trans (map_zero _).symm)))
  obtain ⟨t,nt⟩ := DFunLike.ne_iff.mp ne
  exact ⟨_,range_blocked (m.joint x.val) x.property ⟨t,rfl⟩,
    range_blocked (m.joint x.val) (show M v x.val = 0 from hx) ⟨t,rfl⟩,nt⟩

omit [FiniteDimensional K U] in
theorem common_image (u : U) (hu : u ≠ 0) (h : 3 ≤ finrank K (M u).ker) :
    finrank K (blocked B u) = 2 ∧
    ∃ Y : Submodule K (Z →ₗ[K] F), finrank K Y = 1 ∧
      ∀ v : U, ∀ s ∈ blocked B u, sight B v s ∈ Y := by
  let L := blocked B u
  let T : U →ₗ[K] L →ₗ[K] Z →ₗ[K] F :=
    { toFun := fun v => (sight B v).domRestrict L
      map_add' := by intros;rw [map_add];rfl
      map_smul' := by intros;rw [map_smul];rfl }
  have bad (v : U) : 1 ≤ finrank K (T v).ker := by
    obtain ⟨s,hs,hv,sn⟩ := intersection B M m u hu h v
    apply Submodule.one_le_finrank_iff.mpr
    apply Submodule.ne_bot_iff _ |>.mpr
    refine ⟨⟨s,hs⟩,?_,fun eq => sn (congrArg Subtype.val eq)⟩
    change s ∈ (sight B v).ker
    rw [sight_kernel]
    exact hv
  have cap : finrank K L ≤ 2 := m.cap u hu
  have sm (v : U) : finrank K (T v).range ≤ 1 := by
    have ht := (T v).finrank_range_add_finrank_ker
    have b := bad v
    omega
  have free (s : L) (kill : ∀ v : U, T v s = 0) : s = 0 := by
    apply Subtype.ext
    change s.val = 0
    by_contra hn
    apply m.free (Submodule.span K {s.val}) (finrank_span_singleton hn)
    intro v
    rw [Submodule.span_singleton_le_iff_mem,← sight_kernel]
    exact kill v
  have two : 2 ≤ finrank K L := by
    by_contra! lo
    have all (v : U) : (T v).ker = ⊤ := by
      have hle := (T v).ker.finrank_le
      exact Submodule.eq_top_of_finrank_eq (by have := bad v;omega)
    obtain ⟨s,_,sn⟩ := Submodule.ne_bot_iff _ |>.mp (Submodule.one_le_finrank_iff.mp (bad 0))
    exact sn (free _ (fun v => LinearMap.mem_ker.mp (by rw [all];trivial)))
  obtain ⟨Y,dy,sub⟩ := rank_one_image T two sm free
  exact ⟨le_antisymm cap two,Y,dy,fun v s hs => sub v ⟨⟨s,hs⟩,rfl⟩⟩

end Coupled
end
end Square39
