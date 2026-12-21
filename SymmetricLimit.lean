module

public import RankDrop

@[expose] public section

/-! With no common blocked line and blocked dimension at most
one everywhere, symmetric pencils form at most a line. -/
namespace High39
open Matrix Module MMRank Projection44 Rank38 Square39 Moving39 Rank344 Five39
noncomputable section
variable {K I : Type*} [Field K] [Fintype I]
variable {a : Square K I} {η : V K} {J : Chart K} {u : P3 K}
variable {S : Set (V K)} {f g r s : V K}

section
variable {U X Z F : Type*} [AddCommGroup U] [Module K U] [FiniteDimensional K U]
  [AddCommGroup X] [Module K X] [FiniteDimensional K X]
  [AddCommGroup F] [Module K F] [AddCommGroup Z] [Module K Z]
  (B : Z →ₗ[K] U →ₗ[K] X →ₗ[K] F)

omit [Fintype I] in
theorem symmetric_limit [IsAlgClosed K] (hu : finrank K U = 3)
    (hx : finrank K X = 4)
    (cap : ∀ u : U, u ≠ 0 → finrank K (blocked B u) ≤ 1)
    (free : ∀ L : Submodule K X, finrank K L = 1 → ¬∀ u : U, L ≤ blocked B u)
    (H : Submodule K (U →ₗ[K] X)) (hsym : H ≤ jointSymmetrizer B)
    (Y : Submodule K (U →ₗ[K] U →ₗ[K] X))
    (hy : ∀ T ∈ Y, ∀ u, T u ∈ H) (sym : ∀ T ∈ Y, ∀ u v, T u v = T v u) :
    finrank K Y ≤ 1 := by
  by_cases no : ∀ C ∈ H, ∀ u, u ≠ 0 → C u = 0 → C = 0
  · exact pencil_no_singular hu hx H Y hy sym no
  push Not at no
  obtain ⟨C,hC,u,un,z,cn⟩ := no
  have cr := (singular_line cap (hsym hC) cn un z).2
  have hs := one_singular_line hu B cap free H hsym C hC cr
  have line (T : Y) (v : U) : T.val v ∈ Submodule.span K {C} := by
    obtain ⟨w,wn,x,xn,h⟩ := rank_drop hu hu hx.le T.val
    exact crosses_line hu H C cn cr hs T.val (hy _ T.property) (sym _ T.property)
      w wn (hs _ (hy _ T.property w) x xn h) v
  obtain ⟨p,hp⟩ := DFunLike.ne_iff.mp cn
  let ev := (LinearMap.applyₗ p).domRestrict Y
  have inj : Function.Injective ev := by
    intro T S he
    apply Subtype.ext
    apply LinearMap.ext
    intro v
    obtain ⟨t,ht⟩ := Submodule.mem_span_singleton.mp (line T v)
    obtain ⟨s,hss⟩ := Submodule.mem_span_singleton.mp (line S v)
    have eq : t = s := by
      apply smul_left_injective K (show C p ≠ 0 from hp)
      change (t • C) p = (s • C) p
      rw [ht,hss,sym _ T.property v p,sym _ S.property v p]
      exact DFunLike.congr_fun he v
    rw [← ht,← hss,eq]
  have inc : ev.range ≤ Submodule.span K {C} := by rintro _ ⟨T,rfl⟩; exact line T p
  have b := Submodule.finrank_mono inc
  rwa [LinearMap.finrank_range_of_inj inj,finrank_span_singleton cn] at b

end

end
end High39
