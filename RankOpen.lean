module

public import Resolvent

@[expose] public section

/-! Elementary rank avoidance over an infinite field. No topology or
characteristic restriction is needed. -/
namespace Rank38
open Module LinearMap
noncomputable section

variable {K X Y : Type*} [Field K] [AddCommGroup X] [Module K X]
  [FiniteDimensional K X] [AddCommGroup Y] [Module K Y]

theorem finite_drop (A B : X →ₗ[K] Y) :
    Set.Finite {c : K | finrank K (B - c • A).range < finrank K A.range} := by
  let R := A.range
  obtain ⟨b,hb⟩ := A.rangeRestrict.exists_rightInverse_of_surjective A.range_rangeRestrict
  obtain ⟨p,hp⟩ := R.subtype.exists_leftInverse_of_injective R.ker_subtype
  let T : End K R := p.comp (B.comp b)
  apply T.finite_hasEigenvalue.subset
  intro c hc
  by_contra h
  let g := (B - c • A).rangeRestrict.comp b
  have he (x : R) : p (g x).val = shifted T c x := by
    have bx : A (b x) = x.val := congrArg Subtype.val (DFunLike.congr_fun hb x)
    have px : p x.val = x := DFunLike.congr_fun hp x
    change p (B (b x) - c • A (b x)) = p (B (b x)) - c • x
    rw [bx,map_sub,map_smul,px]
  have inj : Function.Injective g := by
    intro x y hxy
    apply regular_inj T c h
    rw [← he,← he,hxy]
  exact (not_lt_of_ge (LinearMap.finrank_le_finrank_of_injective inj)) hc

variable {U : Type*} [AddCommGroup U] [Module K U]
theorem finite_hit (L : Submodule K U) (x y : U) (hx : x ∉ L) :
    Set.Finite {c : K | x - c • y ∈ L} := by
  apply Set.Subsingleton.finite
  intro c hc d hd
  by_contra he
  have h : (c - d) • y ∈ L := by
    rw [sub_smul,show c • y - d • y = (x - d • y) - (x - c • y) from by abel]
    exact L.sub_mem hd hc
  have hy := (L.smul_mem_iff (sub_ne_zero.mpr he)).mp h
  exact hx ((L.sub_mem_iff_left (L.smul_mem c hy)).mp hc)

theorem open_rank [Infinite K] (T : U →ₗ[K] X →ₗ[K] Y) (u : U)
    {ι : Type*} [Finite ι] (L : ι → Submodule K U) (proper : ∀ i, L i ≠ ⊤) :
    ∃ v : U, finrank K (T u).range ≤ finrank K (T v).range ∧ ∀ i, v ∉ L i := by
  obtain ⟨x,hx⟩ := Submodule.exists_forall_notMem_of_forall_ne_top L proper
  have exc := Set.finite_iUnion (fun i => finite_hit (L i) x u (hx i))
  obtain ⟨c,hc⟩ := ((finite_drop (T u) (T x)).union exc).exists_notMem
  refine ⟨x - c • u,?_,fun i h => hc (Or.inr (Set.mem_iUnion.mpr ⟨i,h⟩))⟩
  rw [map_sub,map_smul]
  exact le_of_not_gt (fun h => hc (Or.inl h))

end
end Rank38
