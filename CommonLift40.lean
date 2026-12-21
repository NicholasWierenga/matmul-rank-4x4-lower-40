module

public import Overlap40
public import LowLift40

@[expose] public section

/-! Construct a common five-space by differentiating the matches at
one freely chosen chart. The common-row lemma makes all matches agree. -/
namespace Length39.Small
open Matrix Module MMRank Projection44 Rank38 Square39 Moving39 High39 Three SixLimit
noncomputable section
variable {K I : Type*} [Field K] [Fintype I]
variable {a : Square K I} {η f : V K} {J : Chart K} {R : Test K}
variable {c : I → Kˣ} {S : Set (V K)}

namespace Glue

variable [CharZero K]
variable {d : I → Kˣ} {g : V K} {L : Chart K} {T : Test K} {δ : Diff K}

variable [IsAlgClosed K]
abbrev common (a : Square K I) (η f : V K) (J : Chart K) : Submodule K (M4 K) :=
  sheet a η f ⊓ ⨅ g, ⨅ (_ : Nearby a η f J g), sheet a η g

omit [IsAlgClosed K] in
theorem common_le (n : Nearby a η f J g) : common a η f J ≤ sheet a η g :=
  inf_le_right.trans (iInf_le_of_le g (iInf_le _ n))

theorem many (G : Low (a.rescale c) η J R f)
    (rect : RectBound K 3 33) (dense : FreeLow a η S) (free : FreeOver (constSet a η) f)
    (U : Set (V K)) (ou : OpenLine K U) (nu : U.Nonempty) :
    ∃ g ∈ S ∩ U, Nearby a η f J g := by
  obtain ⟨g,hg,_,n⟩ := nearby_on G rect dense free U ou nu Set.univ
    (by intro x hx y;simp) Set.univ_nonempty
  exact ⟨g,hg,n⟩

theorem common_lift (G : Low (a.rescale c) η J R f)
    (rect : RectBound K 3 33) (dense : FreeLow a η S) (free : FreeOver (constSet a η) f)
    {X : M4 K} (m : X ∈ sheet a η f) :
    ∃ s, X - vecMulVec f s ∈ common a η f J := by
  obtain ⟨F,fix⟩ := chooseDiff free R
  let A := (left J).comp ((matrixDiff X).comp F)
  let B := projected (a.rescale c) η J
  have match_all (g : V K) (n : Nearby a η f J g) :
      ∃ t, X - vecMulVec f t ∈ sheet a η g ∧
        ∀ u, A u - vecMulVec u t ∈ B ⊔ fibres (J *ᵥ g) := by
    obtain ⟨inc,move,d,L,T,H⟩ := n
    obtain ⟨t,l⟩ := match_lift G H inc move m
    exact ⟨t,l,derivative_match G H inc move m l F fix⟩
  have rep : DenseRep B A := by
    intro W ow nw
    obtain ⟨g,_,gw,n⟩ := nearby_on G rect dense free Set.univ (by intro x hx y;simp)
      Set.univ_nonempty W ow nw
    obtain ⟨t,_,k⟩ := match_all g n
    let μ := J *ᵥ g
    obtain ⟨Y,b,Z,z,e⟩ := Submodule.mem_sup.mp (k μ)
    obtain ⟨r,rfl⟩ := mem_fibres.mp z
    refine ⟨μ,gw,r+t,rep_iff.mpr ?_⟩
    rw [vecMulVec_add,add_comm (vecMulVec μ r),← sub_sub,← e,add_sub_cancel_right]
    exact b
  obtain ⟨s,all⟩ := common_row G rect rep
  refine ⟨s,Submodule.mem_inf.mpr ⟨Submodule.sub_mem _ m (Submodule.mem_sup_right
    (show vecMulVec f s ∈ fibres f from ⟨s,rfl⟩)),?_⟩⟩
  rw [Submodule.mem_iInf]
  intro g
  rw [Submodule.mem_iInf]
  intro n
  obtain ⟨t,l,k⟩ := match_all g n
  have e : s - t = 0 := by
    apply no_fibre G n.1
    intro u
    have diff := Submodule.sub_mem _ (k u) (Submodule.mem_sup_left (all u))
    rwa [sub_sub_sub_cancel_left,← vecMulVec_sub] at diff
  rwa [sub_eq_zero.mp e]

theorem project_common (G : Low (a.rescale c) η J R f)
    (rect : RectBound K 3 33) (dense : FreeLow a η S) (free : FreeOver (constSet a η) f) :
    (common a η f J).map (left J) = projected (a.rescale c) η J := by
  rw [← project_sheet G]
  apply le_antisymm (Submodule.map_mono inf_le_left)
  rintro _ ⟨X,m,rfl⟩
  obtain ⟨s,k⟩ := common_lift G rect dense free m
  refine ⟨_,k,?_⟩
  change J * (X - vecMulVec f s) = J * X
  rw [Matrix.mul_sub,mul_vecMulVec,G.rd.hf,zero_vecMulVec,sub_zero]

theorem dim_common (G : Low (a.rescale c) η J R f)
    (rect : RectBound K 3 33) (dense : FreeLow a η S) (free : FreeOver (constSet a η) f) :
    finrank K (common a η f J) = 5 := by
  obtain ⟨g,_,n⟩ := many G rect dense free Set.univ (by intro x hx y;simp) Set.univ_nonempty
  have le := common_le n
  obtain ⟨inc,move,d,L,T,H⟩ := n
  have eq : common a η f J ⊓ fibres f = ⊥ := by
    apply bot_unique
    rw [← reverse_transverse G H inc move]
    exact inf_le_inf_right _ le
  have e := count_kernel (left J) (common a η f J)
  rw [project_common G rect dense free,ker_left G.ker,eq,finrank_bot,add_zero,G.five] at e
  exact e.symm

theorem common_dense (G : Low (a.rescale c) η J R f)
    (rect : RectBound K 3 33) (dense : FreeLow a η S) (free : FreeOver (constSet a η) f) :
    LowLift.Dense a η S (common a η f J) := by
  intro U ou nu
  obtain ⟨g,hg,n⟩ := many G rect dense free U ou nu
  obtain ⟨d,L,T,H⟩ := n.2.2
  refine ⟨g,hg,d,L,T,H,?_,H.onto rect⟩
  have eq : common a η f J ⊓ fibres g = ⊥ := by
    apply bot_unique
    rw [← transverse G n.1]
    exact inf_le_inf_right _ inf_le_left
  have e := count_kernel (left L) (common a η f J)
  rw [ker_left H.ker,eq,finrank_bot,add_zero,dim_common G rect dense free] at e
  apply Submodule.eq_of_le_of_finrank_le
  · rw [← project_sheet H]
    exact Submodule.map_mono (common_le n)
  exact H.five.le.trans e.ge

end Glue
end
end Length39.Small

namespace Length39.Small
open Matrix Module MMRank Projection44 Rank38 Square39 Moving39 High39 Three SixLimit
noncomputable section
variable {K I : Type*} [Field K] [Fintype I] [CharZero K] [IsAlgClosed K]
variable {a : Square K I} {η f : V K} {J : Chart K} {R : Test K}
variable {c : I → Kˣ} {S : Set (V K)}

theorem lift_five (rect : RectBound K 3 33) (dense : FreeLow a η S) :
    ∃ C : Submodule K (M4 K), finrank K C = 5 ∧ LowLift.Dense a η S C := by
  obtain ⟨f,_,free,c,J,R,G⟩ := dense (Glue.constSet a η) (Glue.const_finite _ _) Set.univ
    (by intro x hx y;simp) Set.univ_nonempty
  exact ⟨_,Glue.dim_common G rect dense free,Glue.common_dense G rect dense free⟩

end
end Length39.Small
#print axioms Length39.Small.lift_five
