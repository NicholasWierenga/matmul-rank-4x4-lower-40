module

public import PairCost

@[expose] public section

/-! The three equations based at the first direction leave at
least nine independent layouts. Their other three commutators
are supported on the zero set of the first direction. -/
namespace High39.Growth
open Matrix Module MMRank Projection44 Rank38 Square39 Moving39 Rank344 Five39
noncomputable section
variable {K I : Type*} [Field K] [Fintype I]
variable {M : Submodule K (I → K)}
variable (D : FourLabels M) (B : Submodule K (I → K))

abbrev initial := (edge D B 0 1).rangeRestrict.prod
  ((edge D B 0 2).rangeRestrict.prod (edge D B 0 3).rangeRestrict)
abbrev partials := (initial D B).ker

theorem partial_dim (activeB : ∀ i, active B i) (dim : finrank K (M * B) = 15)
    (db : finrank K B = 12) : 9 ≤ finrank K (partials D B) := by
  have e1 := edge_cost D B activeB dim 0 1 2 3 (by decide) (by decide) (by decide) (by decide) (by decide)
  have e2 := edge_cost D B activeB dim 0 2 1 3 (by decide) (by decide) (by decide) (by decide) (by decide)
  have e3 := edge_cost D B activeB dim 0 3 1 2 (by decide) (by decide) (by decide) (by decide) (by decide)
  have cap := (initial D B).range.finrank_le
  rw [Module.finrank_prod,Module.finrank_prod] at cap
  have sum := (initial D B).finrank_range_add_finrank_ker
  rw [show finrank K (Layout B) = 48 by simp [Layout,Module.finrank_pi_fintype,db]] at sum
  unfold partials
  omega

omit [Fintype I] in
theorem partial_all (x : partials D B) (i : Fin 4) :
    D.w 0 * (x.val i).val = D.w i * (x.val 0).val := by
  have e := LinearMap.mem_ker.mp x.property
  fin_cases i
  · rfl
  · exact sub_eq_zero.mp (congrArg (fun t => t.1.val) e)
  · exact sub_eq_zero.mp (congrArg (fun t => t.2.1.val) e)
  · exact sub_eq_zero.mp (congrArg (fun t => t.2.2.val) e)

abbrev hidden := (M*B) ⊓ (LinearMap.mulLeft K (D.w 0)).ker

omit [Fintype I] in
theorem hidden_edge (x : partials D B) (i j : Fin 4) :
    edge D B i j x.val ∈ hidden D B := by
  refine ⟨edge_mem _ _ _ _ _,?_⟩
  change D.w 0 * edge D B i j x.val = 0
  rw [edge_read,mul_sub,mul_left_comm (D.w 0),mul_left_comm (D.w 0),
    partial_all,partial_all,mul_left_comm,sub_self]

abbrev residual (i j : Fin 4) :=
  ((edge D B i j).domRestrict (partials D B)).codRestrict (hidden D B)
    (fun x => hidden_edge D B x i j)

abbrev errors := (residual D B 2 3).prod ((residual D B 3 1).prod (residual D B 1 2))

abbrev Triple (H : Submodule K (I → K)) := H × H × H

def relation : Triple (hidden D B) →ₗ[K] (I → K) where
  toFun t := D.w 1 * t.1.val + D.w 2 * t.2.1.val + D.w 3 * t.2.2.val
  map_add' := by intro x y;simp only [Prod.fst_add,Prod.snd_add,Submodule.coe_add,mul_add];abel
  map_smul' := by
    intro c t
    simp only [Prod.smul_fst,Prod.smul_snd,Submodule.coe_smul,mul_smul_comm,smul_add,RingHom.id_apply]

omit [Fintype I] in
theorem syzygy : (errors D B).range ≤ (relation D B).ker := by
  rintro _ ⟨x,rfl⟩
  change D.w 1 * edge D B 2 3 x.val + D.w 2 * edge D B 3 1 x.val + D.w 3 * edge D B 1 2 x.val = 0
  rw [edge_read,edge_read,edge_read]
  ring

omit [Fintype I] in
theorem hidden_sub : hidden D B ≤ (relation D B).range := by
  intro x hx
  let u : hidden D B := ⟨x,hx⟩
  refine ⟨(u,u,u),?_⟩
  change D.w 1 * x + D.w 2 * x + D.w 3 * x = x
  have e := congrArg (fun q => q*x) D.sum
  simp only [add_mul,one_mul,show D.w 0 * x = 0 from hx.2,zero_add] at e
  exact e

end
end High39.Growth
