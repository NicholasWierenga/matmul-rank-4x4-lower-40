module

public import PencilSample
public import MomentRows

@[expose] public section

/-! If the six-dimensional first conductor were compatible with
the two columns, projection to three rows would force a fixed left
kernel on all full tests. -/
namespace Square39
open Matrix Module MMRank Projection44
noncomputable section
variable {K I : Type*} [Field K] [Fintype I]
variable (a : Square K I)

namespace PencilFrame
variable {a} {η : V K} {J : Chart K} (F : PencilFrame a η J)

include F in
theorem collapse [Infinite K] (u₀n : F.T.u₀ ≠ 0) (he : finrank K (Rank344.E a η) = 6)
    (r : V K) : ∃ u : P3 K, ∀ C ∈ Rank344.Phys a η, (r-u ᵥ* J) ᵥ* C = 0 := by
  let E := LinearEquiv.ofBijective F.readMap (F.read_bijective he)
  let L := (Rank344.Phys a η).subtype.comp E.symm.toLinearMap
  let S := {t : K | F.T.u₀ ⬝ᵥ F.B.p t ≠ 0}
  have inf : S.Infinite := F.B.many F.T.u₀ u₀n
  have mem (v : Six K) : L v ∈ Rank344.Phys a η := (E.symm v).property
  have curve (t : K) : J*L (moments 6 t) = vecMulVec (F.B.p t) (F.B.c t) :=
    F.B.curve _ (F.regular _ (mem _)) t (E.apply_symm_apply _)
  let g := (vecMulBilin K K r).comp L
  have prop (t : K) (ht : t ∈ S) : ∃ s : K, g (moments 6 t) = s • F.B.c t :=
    F.B.same_line _ _
      (F.T.line _ (mem _) _ _ (F.B.cn t) (curve t) ht r _ _)
      (F.T.line _ (mem _) _ _ (F.B.cn t) (curve t) ht r _ _)
  obtain ⟨u,hu⟩ := F.B.proportional S inf g prop
  let f := (vecMulBilin K K (r-u ᵥ* J)).comp L
  have zero (t : K) (ht : t ∈ S) : f (moments 6 t) = 0 := by
    change (r-u ᵥ* J) ᵥ* L (moments 6 t) = 0
    rw [sub_vecMul,vecMul_vecMul,curve,vecMul_vecMulVec,sub_eq_zero]
    exact hu t ht
  refine ⟨u,?_⟩
  intro C hc
  have all := Blocks.vanish S inf f zero (E ⟨C,hc⟩)
  change (r-u ᵥ* J) ᵥ* (E.symm (E ⟨C,hc⟩)).val = 0 at all
  rwa [LinearEquiv.symm_apply_apply] at all

end PencilFrame
end
end Square39
