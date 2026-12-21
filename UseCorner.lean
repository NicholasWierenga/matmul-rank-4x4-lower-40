module

public import Corner

@[expose] public section

/-! At every good center choose an evaluation row with all
coefficients nonzero. -/
namespace Five39
open Matrix Module MMRank Projection44 Rank38 Square39 Moving39
noncomputable section
variable {K I : Type*} [Field K] [Fintype I]
omit [Fintype I] in
theorem open_bijection [Infinite K] {X Y U : Type*} [AddCommGroup X] [Module K X]
    [FiniteDimensional K X] [AddCommGroup Y] [Module K Y] [FiniteDimensional K Y]
    [AddCommGroup U] [Module K U]
    (T : U →ₗ[K] X →ₗ[K] Y) {u : U} (bij : Function.Bijective (T u))
    (dy : 0 < finrank K Y) {ι : Type*} [Finite ι] (L : ι → Submodule K U) (prop : ∀ i, L i ≠ ⊤) :
    ∃ v, v ≠ 0 ∧ Function.Bijective (T v) ∧ ∀ i, v ∉ L i := by
  obtain ⟨v,high,ok⟩ := open_rank T u L prop
  rw [LinearMap.range_eq_top.mpr bij.2,finrank_top] at high
  have vn : v ≠ 0 := fun e => by
    rw [e,map_zero,LinearMap.range_zero,finrank_bot] at high
    omega
  have full := Submodule.eq_top_of_finrank_eq (le_antisymm (Submodule.finrank_le _) high)
  have he : finrank K X = finrank K Y := (LinearEquiv.ofBijective _ bij).finrank_eq
  have hh := (T v).finrank_range_add_finrank_ker
  have inj := LinearMap.ker_eq_bot.mp (Submodule.finrank_eq_zero.mp
    (by omega : finrank K (T v).ker = 0))
  exact ⟨v,vn,⟨inj,LinearMap.range_eq_top.mp full⟩,ok⟩

variable (a : Square K I)
open Rank344
variable (η : V K) (J : Chart K)
variable (R : Test K) (f : V K) [IsAlgClosed K]
variable (rd : Ready a η J R f) (hr : Fintype.card I = 38) (mx : Maximal a η)
variable (safe : safeAmple (pts a η) J) (hz : finrank K (Z3 a η J) = 5)
include rd hr mx safe hz

theorem corner_of_test {u : P3 K} (hu : u ≠ 0) (test : Function.Bijective (jRows a η J u)) :
    Corner a η J u := by
  obtain ⟨d,_,j⟩ := dimensions5 _ _ _ _ _ rd hr mx safe hz
  refine ⟨rd.core.hη,rd.core.h1,hu,d,no_plane_five _ _ _ _ _ rd hr hz.le,test,?_⟩
  intro v vn
  have cap := wide5 _ _ _ _ _ rd hr mx safe hz v vn
  have hi := LinearMap.finrank_range_add_finrank_ker (K:=K) (V:=JJ a η J) (V₂:=V K) (jRows a η J v)
  omega

theorem corner_exists :
    ∃ u, Corner a η J u ∧ ∀ i, word a η J u i ≠ 0 := by
  obtain ⟨u,_,test⟩ := onto5 _ _ _ _ _ rd hr mx safe hz
  let L := fun i => ((LinearMap.proj i).comp (word a η J)).ker
  have prop (i : I) : L i ≠ ⊤ := by
    intro h
    obtain ⟨w,hw⟩ := rd.core.h1
    have e : word a η J w i = 0 := h.ge (show w ∈ (⊤ : Submodule K (P3 K)) from trivial)
    rw [hw,Pi.one_apply] at e
    exact one_ne_zero e
  obtain ⟨v,nz,b,ok⟩ := open_bijection (X:=JJ a η J) (Y:=V K) (jRows a η J) test
    (by simp [V]) L prop
  exact ⟨v,corner_of_test _ _ _ _ _ rd hr mx safe hz nz b,
    fun i e => ok i (LinearMap.mem_ker.mpr e)⟩

end
end Five39
