module

public import FreeCenter
public import NarrowSet

@[expose] public section

/-! A hypothetical length-38 algorithm would therefore have
exactly three full column maps. -/
namespace High39.Last
open Matrix Module MMRank Projection44 Rank38 Square39 Moving39 Rank344 Five39 High39.Growth
noncomputable section
variable {K I : Type*} [Field K] [Fintype I]
variable {a : Square K I} {η : V K} {J : Chart K} {u : P3 K}
variable {S : Set (V K)} {f g r s : V K}
variable {v : V K}

variable {D : Submodule K (Maps K)}

namespace Setting
variable (A : Setting a η S v)
include A

theorem preserve [Infinite K] (sub : fullMaps a η ≤ D) (small : finrank K D ≤ 4) :
    ∃ T : Set (V K), OpenLine K T ∧ T.Nonempty ∧ T ⊆ S ∧
      ∀ f ∈ T, finrank K (D.map (restrict f)) = finrank K D := by
  let _ : AddCommGroup D := Submodule.addCommGroup (R:=K) (M:=Maps K) _
  obtain ⟨f,hf,free⟩ := A.free_center sub small
  let W := wedge (K:=K) (X:=D) (Y:=V K) D.subtype v
  let P := {g | finrank K (W g).ker ≤ 0}
  have op : OpenLine K P := kernel_open W 0
  have eq (g : V K) (hg : g ∈ S) : (W g).ker =
      fibre (K:=K) (X:=D) (Y:=V K) D.subtype g :=
    wedge_ker (K:=K) (X:=D) (Y:=V K) D.subtype v g (A.good g hg)
  have fp : f ∈ P := by
    change finrank K (W f).ker ≤ 0
    rw [eq _ hf,free,finrank_bot]
  refine ⟨S ∩ P,A.window.line.inter op,⟨f,hf,fp⟩,Set.inter_subset_left,?_⟩
  rintro g ⟨hg,hp⟩
  have bot : (W g).ker = ⊥ := Submodule.finrank_eq_zero.mp (Nat.eq_zero_of_le_zero hp)
  rw [eq g hg] at bot
  have inj : Function.Injective ((restrict g).domRestrict D) := by
    apply (injective_iff_map_eq_zero _).mpr
    intro F h
    have mem : F ∈ fibre (K:=K) (X:=D) (Y:=V K) D.subtype g :=
      fun x hx => DFunLike.congr_fun h ⟨x,hx⟩
    exact (bot.le mem)
  rw [← LinearMap.range_domRestrict,LinearMap.finrank_range_of_inj inj]

variable [IsAlgClosed K]
theorem no_four (hr : Fintype.card I = 38) (one : finrank K (defects a η S v) = 1)
    (sub : fullMaps a η ≤ D) (size : finrank K D = 4)
    (inside : ∀ f ∈ S, D.map (restrict f) ≤ projectedMaps a η f) : False := by
  obtain ⟨T,op,live,le,full⟩ := A.preserve sub size.le
  apply (A.narrow op live le).not_settled hr (A.narrow_one one op live le) (D:=D)
  intro f hf
  apply Submodule.eq_of_le_of_finrank_le (inside f (le hf))
  rw [full f hf,size]
  exact A.projected_physical hr one (le hf)

theorem three (hr : Fintype.card I = 38) (one : finrank K (defects a η S v) = 1) :
    finrank K (fullMaps a η) = 3 := by
  have lo := A.lower_three
  have hi := A.full_physical hr one
  have ne : finrank K (fullMaps a η) ≠ 4 :=
    fun e => A.no_four hr one le_rfl e (fun f _ => mapped_full a η f)
  omega

end Setting
end
end High39.Last
#print axioms High39.Last.Setting.not_settled
#print axioms High39.Last.Setting.no_four
#print axioms High39.Last.Setting.three
