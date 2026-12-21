module

public import FiveRequired

@[expose] public section

/-! Under the cap on blocked rows and without a universal
blocked line, the three-dimensional quotient has at most one
independent symmetrizer. -/
namespace Five39
open Matrix Module MMRank Projection44 Rank38 Rank344
noncomputable section
variable {K U S F Z : Type*} [Field K]
  [AddCommGroup U] [Module K U] [FiniteDimensional K U]
  [AddCommGroup S] [Module K S] [FiniteDimensional K S]
  [AddCommGroup F] [Module K F] [AddCommGroup Z] [Module K Z]

theorem quotient_small [IsAlgClosed K] (hu : finrank K U = 3) (hs : finrank K S = 3)
    (B : Z →ₗ[K] U →ₗ[K] S →ₗ[K] F)
    (cap : ∀ u : U, u ≠ 0 → finrank K (blocked B u) ≤ 1)
    (free : ∀ L : Submodule K S, finrank K L = 1 → ¬∀ u : U, L ≤ blocked B u)
    (G : Submodule K (U →ₗ[K] S)) (hg : G ≤ jointSymmetrizer B) :
    finrank K G ≤ 1 := by
  by_cases good : ∀ T ∈ G, ∀ u, u ≠ 0 → T u = 0 → T = 0
  · exact small_injective hu ⊤ (by rw [finrank_top,hs]) _ (by intros; trivial) good
  push Not at good
  obtain ⟨X,hx,u,hu0,hxu,hx0⟩ := good
  have hr := (singular_line cap (hg hx) hx0 hu0 hxu).2
  have dim : finrank K X.ker = 2 := by
    have ht := X.finrank_range_add_finrank_ker
    omega
  have nbot : X.range ≠ ⊥ := fun h => by rw [h,finrank_bot] at hr; contradiction
  obtain ⟨x,hx',hn⟩ := X.range.ne_bot_iff.mp nbot
  have le : G ≤ Submodule.span K {X} := by
    intro C hc
    have sing : C.ker ≠ ⊥ := by
      intro h0
      have ci := LinearMap.ker_eq_bot.mp h0
      have cs := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (hu.trans hs.symm)).mp ci
      obtain ⟨t,rfl⟩ := cs x
      have ht : t ≠ 0 := fun he => hn (by rw [he,map_zero])
      have sub : X.ker.map C ≤ blocked B t := by
        rintro _ ⟨v,hv,rfl⟩
        apply mem_blocked.mpr
        intro z
        rw [hg hc z t v]
        exact mem_blocked.mp (range_blocked (hg hx) (LinearMap.mem_ker.mp hv) hx') z
      have bad := (Submodule.finrank_mono sub).trans (cap t ht)
      rw [← LinearMap.range_domRestrict,LinearMap.finrank_range_of_inj (show Function.Injective (C.domRestrict X.ker) from fun _ _ he => Subtype.ext (ci he)),dim] at bad
      omega
    obtain ⟨w,hw,hw0⟩ := C.ker.ne_bot_iff.mp sing
    exact one_singular_line hu B cap free G hg X hx hr C hc w hw0 hw
  exact (Submodule.finrank_mono le).trans_eq (finrank_span_singleton hx0)

end
end Five39
