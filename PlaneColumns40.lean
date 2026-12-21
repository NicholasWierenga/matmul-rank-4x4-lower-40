module

public import TwoReduction40

@[expose] public section

namespace Length39.Small
open Matrix Module MMRank Projection44 Rank38 Square39 Moving39 High39
noncomputable section
variable {K I : Type*} [Field K] [Fintype I]

def planeColumns (a : Square K I) (η x y : V K) : Submodule K (V K × V K) :=
  Submodule.span K {p | ∃ z : I → K, (a.toCoefficients.alpha (vecMulVec η x) * z ∈ B0 a η) ∧
    (a.toCoefficients.alpha (vecMulVec η y) * z ∈ B0 a η) ∧ ∃ h : V K,
    p = (Moving39.block a η z x *ᵥ h, Moving39.block a η z y *ᵥ h)}

end
end Length39.Small

