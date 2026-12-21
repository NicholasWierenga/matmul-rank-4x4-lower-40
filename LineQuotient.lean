module

public import FiberGap

@[expose] public section

/-! A universal blocked line permits passage to a three-dimensional
quotient. Universal blocked planes are already too large. -/
namespace Rank38
open MMRank Module Projection44 Rank344
noncomputable section

variable {K U S F Z : Type*} [Field K]
  [AddCommGroup U] [Module K U] [AddCommGroup S] [Module K S]
  [AddCommGroup F] [Module K F] [AddCommGroup Z] [Module K Z]
variable (B : Z →ₗ[K] U →ₗ[K] S →ₗ[K] F) (L : Submodule K S)
variable (h : ∀ u, L ≤ blocked B u)

def reduced (h : ∀ u, L ≤ blocked B u) : Z →ₗ[K] U →ₗ[K] (S ⧸ L) →ₗ[K] F where
  toFun z :=
    { toFun := fun u => L.liftQ (B z u) (fun _ hs => mem_blocked.mp (h u hs) z)
      map_add' := by
        intro x y
        apply LinearMap.ext
        intro t
        obtain ⟨s,rfl⟩ := L.mkQ_surjective t
        exact DFunLike.congr_fun (map_add (B z) x y) s
      map_smul' := by
        intro c x
        apply LinearMap.ext
        intro t
        obtain ⟨s,rfl⟩ := L.mkQ_surjective t
        exact DFunLike.congr_fun (map_smul (B z) c x) s }
  map_add' := by
    intro z w
    apply LinearMap.ext
    intro u
    apply LinearMap.ext
    intro t
    obtain ⟨s,rfl⟩ := L.mkQ_surjective t
    exact DFunLike.congr_fun (DFunLike.congr_fun (map_add B z w) u) s
  map_smul' := by
    intro c z
    apply LinearMap.ext
    intro u
    apply LinearMap.ext
    intro t
    obtain ⟨s,rfl⟩ := L.mkQ_surjective t
    exact DFunLike.congr_fun (DFunLike.congr_fun (map_smul B c z) u) s

theorem reduced_joint :
    (jointSymmetrizer B).map (moduloLine U L) ≤ jointSymmetrizer (reduced B L h) := by
  rintro _ ⟨C,hc,rfl⟩
  exact fun z u v => hc z u v

variable [FiniteDimensional K S]
theorem reduced_free (hl : finrank K L = 1)
    (free : ∀ P : Submodule K S, (∀ u, P ≤ blocked B u) → finrank K P ≤ 1) :
    ∀ A : Submodule K (S ⧸ L), finrank K A = 1 → ¬∀ u, A ≤ blocked (reduced B L h) u := by
  intro A ha hA
  have ne : A ≠ ⊥ := fun he => by rw [he,finrank_bot] at ha; contradiction
  obtain ⟨x,hx,hx0⟩ := A.ne_bot_iff.mp ne
  obtain ⟨s,rfl⟩ := L.mkQ_surjective x
  have out : s ∉ L := fun hs => hx0 ((Submodule.Quotient.mk_eq_zero L).mpr hs)
  have bad := free (L ⊔ Submodule.span K {s}) fun u =>
    sup_le (h u) ((Submodule.span_singleton_le_iff_mem _ _).mpr
      (mem_blocked.mpr (fun z => mem_blocked.mp (hA u hx) z)))
  rw [Submodule.finrank_sup_span_singleton out,hl] at bad
  omega

variable [FiniteDimensional K F]

theorem reduced_cap (hnz : ∀ z u, B z u = 0 → z = 0 ∨ u = 0)
    (hs : finrank K S = 4) (hf : finrank K F = 3)
    (hz : 6 ≤ finrank K Z) (hl : finrank K L = 1)
    (u : U) (hu : u ≠ 0) : finrank K (blocked (reduced B L h) u) ≤ 1 := by
  let T := reduced B L h
  have hi : Function.Injective (T.flip u) := by
    apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    intro z he
    exact (hnz z u (LinearMap.ext (fun s => DFunLike.congr_fun he (L.mkQ s)))).resolve_right hu
  have he := finrank_le_annihilator_capacity (blocked T u) ⊤ (T.flip u) hi
    (fun _ => le_top) (fun z _ hy => mem_blocked.mp hy z)
  rw [finrank_top,hf,Submodule.finrank_quotient,hs,hl] at he
  change finrank K (blocked T u) ≤ 1
  omega

end
end Rank38
