module

public import HankelCurve
public import PropagationRows

@[expose] public section

/-! Six sample coordinates identify the full physical space. -/
namespace Square39
open Matrix Module MMRank Projection44
noncomputable section
variable {K I : Type*} [Field K] [Fintype I]
variable (a : Square K I)


variable (η : V K) (J : Chart K)

structure PencilFrame where
  T : Tangent a η J
  z : Z3 a η J
  w : Z3 a η J
  x : V K
  y : V K
  B : Blocks (transposeColumn (column a η J z x)) (transposeColumn (column a η J w y))

namespace PencilFrame
variable {a η J} (F : PencilFrame a η J)

abbrev readMap : Rank344.Phys a η →ₗ[K] Six K :=
  (F.B.samples.comp (mulLeftLinearMap (Fin 4) K J)).domRestrict _

theorem regular (C : M4 K) (hc : C ∈ Rank344.Phys a η) :
    Blocks.regular (d:=transposeColumn (column a η J F.z F.x))
      (e:=transposeColumn (column a η J F.w F.y)) (J*C) := by
  have hm : J*C ∈ projected a η J := ⟨_,in_projection _ _ _ F.T.star C hc,rfl⟩
  constructor
  · intro u v
    rw [transpose_pair,transpose_pair]
    exact column_compatible _ _ _ F.T.fr.hη _ _ _ hm _ _
  · intro u v
    rw [transpose_pair,transpose_pair]
    exact column_compatible _ _ _ F.T.fr.hη _ _ _ hm _ _

theorem read_injective [Infinite K] : Function.Injective F.readMap := by
  apply LinearMap.ker_eq_bot.mp
  apply LinearMap.ker_eq_bot'.mpr
  intro X h
  have zero : J*X.val = J*(0 : M4 K) :=
    F.B.sample_ext _ _ (F.regular _ X.property) (F.regular _ (Submodule.zero_mem _))
      (h.trans (map_zero F.readMap).symm)
  rw [Matrix.mul_zero] at zero
  have kill (x : V K) : x ᵥ* X.val = 0 :=
    F.B.joint _ (F.T.zero _ X.property zero x _ _) (F.T.zero _ X.property zero x _ _)
  apply Subtype.ext
  change X.val = 0
  ext i j
  simpa using congrFun (kill (Pi.single i 1)) j

theorem read_bijective [Infinite K] (he : finrank K (Rank344.E a η) = 6) :
    Function.Bijective F.readMap := by
  refine ⟨F.read_injective,LinearMap.range_eq_top.mp (Submodule.eq_top_of_finrank_eq ?_)⟩
  rw [LinearMap.finrank_range_of_inj F.read_injective,Rank344.dim_phys,he]
  simp [Six]

end PencilFrame
end
end Square39
