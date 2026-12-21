module

public import LargeKernel

@[expose] public section

/-! The quotient by the common blocked plane would give a second
rank-one family without a common kernel. Its image line contradicts
surjectivity of a good row. -/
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
variable [FiniteDimensional K Z] [FiniteDimensional K F]
include m

omit [FiniteDimensional K X] [FiniteDimensional K U] in
theorem quotient_small (L : Submodule K S) (hl : finrank K L = 2)
    (Y : Submodule K (Z →ₗ[K] F)) (hy : finrank K Y = 1)
    (mem : ∀ v : U, ∀ s ∈ L, sight B v s ∈ Y)
    (v : U) (vn : v ≠ 0) :
    finrank K ((Y.comap (sight B v)).map L.mkQ) ≤ 1 := by
  let N := Y.comap (sight B v)
  have small : finrank K N < finrank K S := by
    have neq : N ≠ ⊤ := by
      intro top
      have sub : (sight B v).range ≤ Y := by
        rintro _ ⟨s,rfl⟩
        exact (show s ∈ N by rw [top];trivial)
      have dim := Submodule.finrank_mono sub
      have high := sight_wide B M m v vn
      omega
    have lt := Submodule.finrank_lt_finrank_of_lt (lt_top_iff_ne_top.mpr neq)
    rwa [finrank_top] at lt
  let T := L.mkQ.domRestrict N
  have sub : L ≤ T.ker.map N.subtype := fun s hs =>
    ⟨⟨s,mem v s hs⟩,(Submodule.Quotient.mk_eq_zero _).mpr hs,rfl⟩
  have low := Submodule.finrank_mono sub
  rw [Submodule.finrank_map_subtype_eq] at low
  have ht := T.finrank_range_add_finrank_ker
  rw [m.sd] at small
  rw [← LinearMap.range_domRestrict]
  change finrank K T.range ≤ 1
  omega

theorem bound (u : U) (hu : u ≠ 0) : finrank K (M u).ker ≤ 2 := by
  by_contra! large
  obtain ⟨dl,Y,dy,mem⟩ := common_image B M m u hu large
  obtain ⟨w,wn,wg⟩ := m.good
  have onto := (good_kernel B M m w ⟨wn,wg⟩).2
  let L := blocked B u
  let T : X →ₗ[K] U →ₗ[K] (S ⧸ L) :=
    { toFun := fun x => L.mkQ.comp (M.flip x)
      map_add' := by intros;rw [map_add,LinearMap.comp_add]
      map_smul' := by intros;rw [map_smul,LinearMap.comp_smul,RingHom.id_apply] }
  have sym (x : X) (v t : U) : sight B v (M t x) = sight B t (M v x) :=
    LinearMap.ext (fun z => m.joint x z v t)
  have sz : finrank K (S ⧸ L) = 2 := by
    rw [Submodule.finrank_quotient,m.sd]
    unfold L
    omega
  have low (x : X) : finrank K (T x).range ≤ 1 := by
    have dim := (T x).finrank_range_add_finrank_ker
    have high := (T x).range.finrank_le
    rw [m.ud] at dim
    have nz : (T x).ker ≠ ⊥ := by
      intro eq
      rw [eq,finrank_bot] at dim
      omega
    obtain ⟨v,hv,vn⟩ := (T x).ker.ne_bot_iff.mp nz
    have mx : M v x ∈ L := (Submodule.Quotient.mk_eq_zero L).mp (LinearMap.mem_ker.mp hv)
    have sub : (T x).range ≤ (Y.comap (sight B v)).map L.mkQ := by
      rintro _ ⟨t,rfl⟩
      refine ⟨M t x,?_,rfl⟩
      change sight B v (M t x) ∈ Y
      rw [sym]
      exact mem _ _ mx
    exact (Submodule.finrank_mono sub).trans (quotient_small B M m L dl Y dy mem v vn)
  have free (v : U) (h : ∀ x : X, T x v = 0) : v = 0 := by
    by_contra vn
    have sub : (sight B v).range ≤ Y := by
      rintro _ ⟨s,rfl⟩
      obtain ⟨x,rfl⟩ := onto s
      rw [sym]
      exact mem _ _ ((Submodule.Quotient.mk_eq_zero L).mp (h x))
    have lo := sight_wide B M m v vn
    have le := Submodule.finrank_mono sub
    omega
  obtain ⟨P,dp,inc⟩ := rank_one_image T (by rw [m.ud];decide) low free
  have top : P = ⊤ := by
    apply top_unique
    intro s _
    obtain ⟨t,rfl⟩ := L.mkQ_surjective s
    obtain ⟨x,rfl⟩ := onto t
    exact inc x ⟨w,rfl⟩
  rw [top,finrank_top,sz] at dp
  omega

theorem impossible [Infinite K] : False :=
  model_impossible (B:=B) (M:=M)
    ⟨m.ud,m.sd,m.joint,m.inj,m.free,m.good,bound B M m,m.strict⟩

end Coupled
end
end Square39
