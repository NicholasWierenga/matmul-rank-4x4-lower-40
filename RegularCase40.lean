module

public import NoPlane40
public import FullColumns40

@[expose] public section

/-! The four-dimensional regular case on a chart. -/
namespace Length39.Three
open Matrix Module MMRank Projection44 Rank38 Square39 Moving39 Rank344 Five39 High39
open High39.Last
noncomputable section
variable {K I : Type*} [Field K] [Fintype I]

structure Regular (a : Square K I) (η : V K) (J : Chart K) (R : Test K) (f : V K) : Prop
    extends Length39.Small.Good a η J R f 3 where
  fn : f ≠ 0
  loss : no_plane a η J
  b : finrank K (projected a η J) = 4
  d : finrank K (D3 a η J) = 3
  star : finrank K (Rank344.D a η) ≤ 1
  cost : finrank K (M3 a η J * B0 a η) ≤ 21
  full : ∃ u, finrank K (evalH a η J u).range = 4

structure RegularCase (a : Square K I) (η : V K) (S : Set (V K)) : Prop where
  data : Data a η S 3
  pos : 1 ≤ finrank K (fullZ a η)
  dim : finrank K (fullZ a η) ≤ 3
  count : finrank K (fullZ a η) + 4 ≤ 3 * finrank K (fullMaps a η)
  dense : ∀ U : Set (V K), OpenLine K U → U.Nonempty →
    ∃ f ∈ U ∩ S, 3 ≤ finrank K (projectedMaps a η f) ∧
      ∃ c J R, Regular (a.rescale c) η J R f

end
end Length39.Three
