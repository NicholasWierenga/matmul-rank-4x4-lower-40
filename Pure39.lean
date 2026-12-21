module

public import Tables39
public import DropTwo39

@[expose] public section

/-! Quotient the twelve-dimensional ambient space by the represented
tables. Pure tables in the kernel of the resulting pencil come from
actual words in the ten-dimensional family. -/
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
variable {C : Common a η} (L : Representation C D)

def residual := (tables η D).map L.T.range.mkQ

theorem dim (hn : η ≠ 0) (four : finrank K D = 4) :
    finrank K L.residual + finrank K L.T.range ≤ 12 := by
  have sub : L.T.range ≤ tables η D := by
    rintro _ ⟨w,rfl⟩
    exact ⟨L.cols w,LinearMap.ext (L.nil w)⟩
  have h := count_kernel L.T.range.mkQ (tables η D)
  rw [Submodule.ker_mkQ,inf_eq_right.mpr sub] at h
  exact h.le.trans (tables_size hn four)

def pencil : coordinateHyperplane η →ₗ[K] D →ₗ[K] L.residual where
  toFun h := (L.T.range.mkQ.comp (simpleTable D h.val)).codRestrict L.residual
    (fun d => ⟨_,simple_in h d,rfl⟩)
  map_add' := by
    intro g h
    apply LinearMap.ext
    intro d
    apply Subtype.ext
    change L.T.range.mkQ (simpleTable D (g.val+h.val) d) =
      L.T.range.mkQ (simpleTable D g.val d) + L.T.range.mkQ (simpleTable D h.val d)
    rw [map_add,LinearMap.add_apply,map_add]
  map_smul' := by
    intro c h
    apply LinearMap.ext
    intro d
    apply Subtype.ext
    change L.T.range.mkQ (simpleTable D (c • h.val) d) = c • L.T.range.mkQ (simpleTable D h.val d)
    rw [map_smul,LinearMap.smul_apply,map_smul]

theorem pure [IsAlgClosed K] (h : coordinateHyperplane η) (hn : h ≠ 0)
    (thick : 2 ≤ finrank K (L.pencil h).ker) :
    ∃ w : Common.Domain a η, w ≠ 0 ∧ ∃ d : D, d ≠ 0 ∧
      L.T w = simpleTable D h.val d ∧ ∃ u : V K, u ≠ 0 ∧ L.T w u = 0 := by
  obtain ⟨d,hd,dn,u,un,e⟩ := singular_in _ thick
  have inside : simpleTable D h.val d ∈ L.T.range :=
    (Submodule.Quotient.mk_eq_zero _).mp (congrArg Subtype.val (LinearMap.mem_ker.mp hd))
  obtain ⟨w,hw⟩ := inside
  refine ⟨w,?_,d,dn,hw,u,un,?_⟩
  · intro z
    obtain ⟨b,hb⟩ := exists_dotProduct_eq_one _ (show h.val ≠ 0 from fun e => hn (Subtype.ext e))
    have h' := congrArg (evaluate b) hw
    rw [z,map_zero,map_zero,evaluate_simple,dotProduct_comm,hb,one_smul] at h'
    exact dn (Subtype.ext h'.symm)
  rw [hw]
  change vecMulVec (d.val u) h.val = 0
  rw [e,zero_vecMulVec]

end Representation
end
end Length39.Section
#print axioms Length39.Section.Representation.pure
