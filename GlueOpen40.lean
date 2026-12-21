module

public import Sheet40

@[expose] public section

/-! Openness along affine lines. -/
namespace Length39.Small
open Matrix Module MMRank Projection44 Rank38 Square39 Moving39 High39 Three SixLimit
noncomputable section
variable {K I : Type*} [Field K] [Fintype I]
variable {a : Square K I} {η f : V K} {J : Chart K} {R : Test K}
variable {c : I → Kˣ} {S : Set (V K)}

namespace Glue

section
variable {U X Y : Type*} [AddCommGroup U] [Module K U]
  [AddCommGroup X] [Module K X] [FiniteDimensional K X]
  [AddCommGroup Y] [Module K Y]

theorem meet [Infinite K] {S T : Set U} (s : OpenLine K S) (t : OpenLine K T)
    (hs : S.Nonempty) (ht : T.Nonempty) : (S ∩ T).Nonempty := by
  obtain ⟨x,hx⟩ := hs
  obtain ⟨y,hy⟩ := ht
  have inj : Function.Injective (fun a : K => 1-a) :=
    fun _ _ e => sub_right_inj.mp e
  have exc := (s x hx (y-x)).union ((t y hy (x-y)).preimage inj.injOn)
  obtain ⟨c,hc⟩ := exc.exists_notMem
  refine ⟨x+c • (y-x),by_contra (fun h => hc (Or.inl h)),?_⟩
  have eq : x+c • (y-x) = y+(1-c) • (x-y) := by module
  rw [eq]
  exact by_contra (fun h => hc (Or.inr h))

theorem affine_inj (Q : U → X →ₗ[K] Y)
    (aff : ∀ x y, ∃ B, ∀ t : K, Q (x+t • y) = Q x + t • B) :
    OpenLine K {u | Function.Injective (Q u)} := by
  intro x hx y
  obtain ⟨B,e⟩ := aff x y
  let P : (K × K) →ₗ[K] X →ₗ[K] Y :=
    ((LinearMap.fst K K K).smulRight (Q x)) + ((LinearMap.snd K K K).smulRight B)
  have h (t : K) : P ((1,0) + t • (0,1)) = Q (x+t • y) := by simp [P,e]
  have h0 : P (1,0) = Q x := by simp [P]
  have op := kernel_open P 0 (1,0) (by
    change finrank K (P (1,0)).ker ≤ 0
    rw [h0,LinearMap.ker_eq_bot.mpr hx,finrank_bot]) (0,1)
  apply op.subset
  intro t ht he
  apply ht
  change finrank K (P ((1,0) + t • (0,1))).ker ≤ 0 at he
  rw [h] at he
  exact LinearMap.ker_eq_bot.mp (Submodule.finrank_eq_zero.mp (Nat.eq_zero_of_le_zero he))
end

end Glue
end
end Length39.Small

