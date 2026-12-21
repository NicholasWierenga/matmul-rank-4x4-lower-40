module

public import Pool39
public import Kernel39

@[expose] public section

/-! A singular pure table exists in every normal direction when
the representation is injective. Otherwise it exists in at least
one direction, which already contradicts the kernel bound. -/
namespace Length39.Section
open Matrix Module MMRank Projection44 Rank38 Square39 Moving39 Rank344 Five39 High39
noncomputable section
variable {K I : Type*} [Field K] [Fintype I]
variable {a : Square K I} {η : V K} {J : Chart K} {u : P3 K}
variable {S : Set (V K)} {f g r s : V K}
variable {R : Test K} {n : ℕ}
open High39.Last DefectRatio
variable {v : V K} {D : Submodule K (Maps K)}


namespace Representation
variable [IsAlgClosed K] {C : Common a η} (L : Representation C D)
  {N : Submodule K (I → K)} (P : Reduction (Rank344.M a η) N)
  (inside : C.merge.range ≤ conductor N (Rank344.M a η)) (prep : Prepared a η)
  (four : finrank K D = 4) (ten : finrank K (Common.Domain a η) = 10)
include P inside prep four ten L

theorem injective_table : L.T.ker = ⊥ := by
  let _ : AddCommGroup D := Submodule.addCommGroup (R:=K) (M:=Maps K) _
  by_contra nontrivial
  obtain ⟨tiny,rigid⟩ := L.kernel P inside prep nontrivial
  have d := L.T.finrank_range_add_finrank_ker
  have bound := L.dim prep.hη four
  rw [ten] at d
  have low : finrank K L.residual ≤ 3 := by omega
  have dh : finrank K (coordinateHyperplane η) = 3 := Nat.add_right_cancel (hyper_dim _ prep.hη)
  obtain ⟨h,hn,thick⟩ := drop_two L.pencil dh four low
  obtain ⟨w,_,d,dn,e,u,un,kill⟩ := L.pure h hn thick
  obtain ⟨i,j,c,cn,eq⟩ := visible dn h.val
  rw [← e,rigid w u un kill,map_zero] at eq
  exact hn (Subtype.ext ((smul_eq_zero.mp eq.symm).resolve_left cn))

theorem impossible : False := by
  let _ : AddCommGroup D := Submodule.addCommGroup (R:=K) (M:=Maps K) _
  have inj := L.injective_table P inside prep four ten
  have dim := L.T.finrank_range_add_finrank_ker
  have bound := L.dim prep.hη four
  rw [inj,finrank_bot,ten] at dim
  have low : finrank K L.residual ≤ 2 := by omega
  obtain ⟨W,fin,E,small,all⟩ := P.preimages C.merge C.merge_inj inside L.q
  let _ : Finite W := fin.to_subtype
  obtain ⟨h,hn,avoid⟩ := avoided (D:=D) prep.hη L.T E small
  have tiny := (L.pencil h).range.finrank_le.trans low
  have eq := (L.pencil h).finrank_range_add_finrank_ker
  rw [four] at eq
  have thick : 2 ≤ finrank K (L.pencil h).ker := by omega
  obtain ⟨w,_,d,dn,e,u,un,kill⟩ := L.pure h hn thick
  have mn : words a η u ≠ 0 := fun e => un (words_injective a η prep.hη
    (e.trans (map_zero _).symm))
  obtain ⟨t,ht⟩ := all w _ (words_mem a η u) mn _ (L.value kill)
  exact avoid w d dn e t ht

end Representation

theorem no_six [IsAlgClosed K] (A : Data a η S 7) (six : finrank K (fullZ a η) = 6) : False := by
  obtain ⟨v,⟨D,T,F,fixed,sub,dim⟩,⟨C⟩⟩ := fixed_setup A six
  have sys : System a η T v D := ⟨F,fixed,sub,dim⟩
  obtain ⟨L⟩ := sys.representation C
  obtain ⟨P⟩ := pool_reduction C A.win.prep F.toJump.dm
  have ten : finrank K (Common.Domain a η) = 10 := by
    unfold Common.Domain
    rw [Module.finrank_prod,six,show finrank K (V K) = 4 by simp [V]]
  exact L.impossible P (in_pool C A.win.prep.hη) A.win.prep dim ten

theorem exact_seven [IsAlgClosed K] (A : Data a η S 7) : finrank K (fullZ a η) = 7 := by
  have low := A.possible.seven rfl
  have high := A.possible.full
  have ne := no_six A
  exact le_antisymm high (Nat.succ_le_of_lt (lt_of_le_of_ne low (Ne.symm ne)))

end
end Length39.Section
#print axioms Length39.Section.exact_seven
