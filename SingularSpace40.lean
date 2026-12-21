module

public import SingularTables40

@[expose] public section

/-! A six-dimensional subspace of tables taking values in three columns contains a singular table. -/
namespace Length39.Four
open Matrix Module MMRank Projection44 Rank38 Square39 Moving39 Rank344 Five39 High39
open High39.Last High39.Growth
noncomputable section
variable {K I : Type*} [Field K] [Fintype I]
variable {a : Square K I} {η : V K} {S : Set (V K)} {f g r s v : V K}


open Length39.Section
variable {D : Submodule K (Maps K)}

def reducedPencil (η : V K) (D : Submodule K (Maps K)) (W : Submodule K (Table K)) : coordinateHyperplane η →ₗ[K] D →ₗ[K] ((tables η D).map W.mkQ) where
  toFun h := (W.mkQ.comp (simpleTable D h.val)).codRestrict ((tables η D).map W.mkQ)
    (fun d => ⟨_,simple_in h d,rfl⟩)
  map_add' := by
    intro g h
    apply LinearMap.ext
    intro d
    apply Subtype.ext
    change W.mkQ (simpleTable D (g.val+h.val) d) =
      W.mkQ (simpleTable D g.val d) + W.mkQ (simpleTable D h.val d)
    rw [map_add,LinearMap.add_apply,map_add]
  map_smul' := by
    intro c h
    apply LinearMap.ext
    intro d
    apply Subtype.ext
    change W.mkQ (simpleTable D (c • h.val) d) = c • W.mkQ (simpleTable D h.val d)
    rw [map_smul,LinearMap.smul_apply,map_smul]


omit [Fintype I] in
theorem singular_space [IsAlgClosed K] (W : Submodule K (Table K)) (sub : W ≤ tables η D)
    (hn : η ≠ 0) (d : finrank K D = 3) (many : 6 ≤ finrank K W) :
    ∃ w ∈ W, w ≠ 0 ∧ ∃ u : V K, u ≠ 0 ∧ w u = 0 := by
  let _ : AddCommGroup D := Submodule.addCommGroup (R:=K) (M:=Maps K) _
  let _ : AddCommGroup ((tables η D).map W.mkQ) := Submodule.addCommGroup (R:=K) (M:=Table K ⧸ W) _
  have h := count_kernel W.mkQ (tables η D)
  rw [Submodule.ker_mkQ,inf_eq_right.mpr sub] at h
  have cap := h.le.trans (tables_size_three hn d)
  have dh : finrank K (coordinateHyperplane η) = 3 := Nat.add_right_cancel (hyper_dim _ hn)
  have small : finrank K ((tables η D).map W.mkQ) ≤ finrank K (coordinateHyperplane η) := by
    rw [dh]
    omega
  let _ : Nontrivial (coordinateHyperplane η) :=
    Module.nontrivial_of_finrank_pos (show 0 < finrank K (coordinateHyperplane η) by omega)
  obtain ⟨A,an,⟨u,un,z⟩,y,yn,eq⟩ := simultaneous_drop (K:=K) (H:=D)
    (U:=V K) (X:=coordinateHyperplane η) (Y:=((tables η D).map W.mkQ))
    D.subtype (reducedPencil η D W).flip d.ge small
  have inside : simpleTable D y.val A ∈ W :=
    (Submodule.Quotient.mk_eq_zero _).mp (congrArg Subtype.val eq)
  refine ⟨_,inside,?_,u,un,?_⟩
  · intro zero
    obtain ⟨b,hb⟩ := exists_dotProduct_eq_one _ (show y.val ≠ 0 from fun e => yn (Subtype.ext e))
    have h' := congrArg (evaluate b) zero
    rw [map_zero,evaluate_simple,dotProduct_comm,hb,one_smul] at h'
    exact an (Subtype.ext h')
  change vecMulVec (A.val u) y.val = 0
  rw [show A.val u = 0 from z,zero_vecMulVec]
end
end Length39.Four
