module

public import IncidentQuiet40
public import ConcurrentDrop40

@[expose] public section

/-! A six-dimensional family of tables on three physical maps contains a simple table whose map is singular. -/
namespace Length39.Four
open Matrix Module MMRank Projection44 Rank38 Square39 Moving39 Rank344 Five39 High39
open High39.Last High39.Growth
noncomputable section
variable {K I : Type*} [Field K] [Fintype I]
variable {a : Square K I} {η : V K} {S : Set (V K)} {f g r s v : V K}


open Length39.Section
variable {C : Common a η} {D : Submodule K (Maps K)}

omit [Fintype I] in
theorem tables_size_three (hn : η ≠ 0) (dim : finrank K D = 3) :
    finrank K (tables η D) ≤ 9 := by
  let _ : AddCommGroup D := Submodule.addCommGroup (R:=K) (M:=Maps K) _
  obtain ⟨y,hy⟩ := High39.Last.outside_small (Submodule.span K {η}) (by rw [finrank_span_singleton hn];decide)
  obtain ⟨b,c,good⟩ := choose_columns hn hy
  have sep : Separating η y b c := by simpa using good 0 0
  let U := tables η D
  let _ : AddCommGroup U := Submodule.addCommGroup (R:=K) (M:=Table K) _
  let E (p : V K) := ((evaluate p).domRestrict U).codRestrict D (fun T => T.property.1 p)
  let T := (E y).prod ((E b).prod (E c))
  have inj : Function.Injective T := by
    apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    intro W w
    have h : evaluate y W.val = 0 := congrArg Subtype.val (congrArg Prod.fst w)
    have l : evaluate b W.val = 0 := congrArg Subtype.val (congrArg (fun s => s.2.1) w)
    have r : evaluate c W.val = 0 := congrArg Subtype.val (congrArg (fun s => s.2.2) w)
    apply Subtype.ext
    apply LinearMap.ext
    intro u
    exact sep (W.val u) (DFunLike.congr_fun W.property.2 u) (DFunLike.congr_fun h u)
      (DFunLike.congr_fun l u) (DFunLike.congr_fun r u)
  exact (LinearMap.finrank_le_finrank_of_injective inj).trans_eq
    (by rw [Module.finrank_prod,Module.finrank_prod,dim])


theorem singular_table [IsAlgClosed K] (L : Representation C D) (hn : η ≠ 0)
    (d : finrank K D = 3) (many : 6 ≤ finrank K L.T.range) :
    ∃ w : Common.Domain a η, L.T w ≠ 0 ∧ ∃ u : V K, u ≠ 0 ∧ L.T w u = 0 := by
  let _ : AddCommGroup D := Submodule.addCommGroup (R:=K) (M:=Maps K) _
  let _ : AddCommGroup L.residual := Submodule.addCommGroup (R:=K) (M:=Table K ⧸ L.T.range) _
  have sub : L.T.range ≤ tables η D := by
    rintro _ ⟨w,rfl⟩
    exact ⟨L.cols w,LinearMap.ext (L.nil w)⟩
  have h := count_kernel L.T.range.mkQ (tables η D)
  rw [Submodule.ker_mkQ,inf_eq_right.mpr sub] at h
  have cap := h.le.trans (tables_size_three hn d)
  have dh : finrank K (coordinateHyperplane η) = 3 := Nat.add_right_cancel (hyper_dim _ hn)
  have small : finrank K L.residual ≤ finrank K (coordinateHyperplane η) := by
    unfold Representation.residual
    rw [dh]
    omega
  let _ : Nontrivial (coordinateHyperplane η) :=
    Module.nontrivial_of_finrank_pos (show 0 < finrank K (coordinateHyperplane η) by omega)
  obtain ⟨A,an,⟨u,un,z⟩,y,yn,eq⟩ := simultaneous_drop (K:=K) (H:=D)
    (U:=V K) (X:=coordinateHyperplane η) (Y:=L.residual)
    D.subtype L.pencil.flip d.ge small
  have inside : simpleTable D y.val A ∈ L.T.range :=
    (Submodule.Quotient.mk_eq_zero _).mp (congrArg Subtype.val eq)
  obtain ⟨w,hw⟩ := inside
  refine ⟨w,?_,u,un,?_⟩
  · intro zero
    obtain ⟨b,hb⟩ := exists_dotProduct_eq_one _ (show y.val ≠ 0 from fun e => yn (Subtype.ext e))
    have h' := congrArg (evaluate b) hw
    rw [zero,map_zero,evaluate_simple,dotProduct_comm,hb,one_smul] at h'
    exact an (Subtype.ext h'.symm)
  rw [hw]
  change vecMulVec (A.val u) y.val = 0
  rw [show A.val u = 0 from z,zero_vecMulVec]

theorem seven_domain (dim : finrank K (fullZ a η) = 3) :
    finrank K (Common.Domain a η) = 7 := by
  unfold Common.Domain
  rw [Module.finrank_prod,dim,show finrank K (V K) = 4 by simp [V]]

theorem table_inj [IsAlgClosed K] (L : Representation C D) (p : Prepared a η)
    (d : finrank K D = 3) (dim : finrank K (fullZ a η) = 3) : L.T.ker = ⊥ := by
  by_contra bad
  have dm : finrank K (Rank344.M a η) = 4 := by
    rw [Rank344.M,a.finrank_alphaOn,show finrank K (coordinateHyperplane η) = 3 from
      Nat.add_right_cancel (hyper_dim _ p.hη),Fintype.card_fin]
  obtain ⟨P⟩ := pool_reduction C p dm
  obtain ⟨tiny,rigid⟩ := L.kernel P (in_pool C p.hη) p bad
  have hi := L.T.finrank_range_add_finrank_ker
  rw [seven_domain dim] at hi
  obtain ⟨w,wn,u,un,z⟩ := singular_table L p.hη d (by omega)
  exact wn (rigid w u un z)

end
end Length39.Four
