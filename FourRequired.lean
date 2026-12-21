module

public import PencilCollapse
public import FullSeparation

@[expose] public section

/-! A hypothetical length-38 square algorithm has projected second
conductor dimension at least four. -/
namespace Square39
open Matrix Module MMRank Projection44
noncomputable section
variable {K I : Type*} [Field K] [Fintype I]
variable (a : Square K I)


variable (η : V K) (J : Chart K) (R : Test K) (f : V K)

theorem at_least_four [IsAlgClosed K] (rd : Rank38.Ready a η J R f)
    (hr : Fintype.card I = 38) : 4 ≤ finrank K (Z3 a η J) := by
  by_contra! bad
  have fr := rd.core
  have low : finrank K (Z3 a η J) ≤ 3 := by omega
  obtain ⟨hz,hd,_,_,d3,e6,onto⟩ :=
    small_dimensions a η J R f rd hr low (no_plane_small a η J R f rd hr low)
  have star := projected_star a η J R f rd hr d3 e6
  obtain ⟨u,hu⟩ := fr.h1
  let _ : Nonempty I := Fintype.card_pos_iff.mp (by omega)
  have un : u ≠ 0 := by
    intro h
    rw [h,map_zero] at hu
    exact zero_ne_one hu
  obtain ⟨z,w,x,y,reg⟩ := column_pencil a η J R fr hr hz onto
  obtain ⟨B⟩ := canonical_blocks _ _ reg
  let F : PencilFrame a η J := ⟨⟨R,fr,hr,hd,hz,star,u,hu⟩,z,w,x,y,B⟩
  obtain ⟨r,out⟩ := outside_chart J (rows_inj _ _ fr.hR)
  obtain ⟨v,all⟩ := F.collapse un e6 r
  have hn : Rank344.D a η ≠ ⊥ := Submodule.one_le_finrank_iff.mp (by omega)
  have he := separate _ _ _ _ _ rd hr hn _ all
  exact out ⟨v,(sub_eq_zero.mp he).symm⟩

end
end Square39

#print axioms Square39.at_least_four
