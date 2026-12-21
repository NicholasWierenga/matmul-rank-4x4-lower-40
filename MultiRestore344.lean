module

public import Restore344
public import MMRank.RankOneHyperplanes

@[expose] public section

/-! Restoring an arbitrary number of scalar conditions on the
three-by-four input costs at most three products per condition. -/
namespace Rect33
open Matrix Module MMRank Projection44 Rank344 Rank39
noncomputable section
open scoped Classical
variable {K I : Type*} [Field K] [Fintype I]

theorem correction_basis {X : Type*} [AddCommGroup X] [Module K X]
    (f : Left (K:=K) →ₗ[K] X) :
    ∃ (x : Fin (finrank K f.range) → Three K) (g : Fin (finrank K f.range) → V K)
      (t : Fin (finrank K f.range) → Left (K:=K) →ₗ[K] K),
      ∀ B, f B = ∑ j, t j B • f (vecMulVec (x j) (g j)) := by
  let q : Three K × V K → f.range :=
    fun e => f.rangeRestrict (vecMulVec e.1 e.2)
  have span : Submodule.span K (Set.range q) = ⊤ := by
    apply top_unique
    intro z _
    obtain ⟨A,hA⟩ := LinearMap.range_eq_top.mp f.range_rangeRestrict z
    rw [← hA,row_sum A,map_sum]
    exact Submodule.sum_mem _ (fun j _ => Submodule.subset_span ⟨(Pi.single j 1,A j),rfl⟩)
  obtain ⟨E,h⟩ := exists_basis_in_spanning_set (Module.finBasis K f.range) _ span
  choose p hp using h
  refine ⟨fun i => (p i).1,fun i => (p i).2,
    fun i => (E.coord i).comp f.rangeRestrict,?_⟩
  intro B
  have e := congrArg f.range.subtype (E.sum_repr (f.rangeRestrict B))
  simp only [← hp,map_sum,map_smul] at e
  exact e.symm

variable (a : Rect K I) (G : Set I) (D : Right (K:=K)) (C : Left (K:=K))

theorem restore_many (hr : Fintype.card I = 32) (id : C * D = 1) :
    G.ncard ≤ 5 + 3 * finrank K (projectBeta a G D).range := by
  let d := finrank K (projectBeta a G D).range
  obtain ⟨x,g,t,zero⟩ := correction_basis (projectBeta a G D)
  let T := ∑ j : Fin d, (t j).smulRight (vecMulVec (x j) (g j))
  let F := (mulLeftLinearMap (Fin 4) K D).comp (LinearMap.id - T)
  have h (B : Left (K:=K)) (i : I) (hi : i ∈ G) : a.toCoefficients.beta (F B) i = 0 := by
    have hz : projectBeta a G D (B - T B) = 0 := by
      rw [map_sub,sub_eq_zero,zero B]
      simp only [T,d,LinearMap.sum_apply,LinearMap.smulRight_apply,map_sum,map_smul]
    exact congrFun hz ⟨i,hi⟩
  let l := Sum.elim
    (fun i : ↥(Gᶜ) => (LinearMap.proj i.val).comp (a.toCoefficients.beta.comp F))
    (fun p : Fin d × Fin 3 => t p.1)
  let r := Sum.elim
    (fun i : ↥(Gᶜ) => (LinearMap.proj i.val).comp a.toCoefficients.alpha)
    (fun p : Fin d × Fin 3 => (LinearMap.proj p.2).comp
      ((LinearMap.applyₗ (g p.1)).comp rowLinearEquiv.toLinearMap))
  let w := Sum.elim (fun i : ↥(Gᶜ) => C * a.W i.val)
    (fun p : Fin d × Fin 3 => vecMulVec (x p.1) (Pi.single p.2 1))
  obtain ⟨b⟩ := Rank344.from_linear_forms l r w (by
    intro B A
    rw [Fintype.sum_sum_type,Fintype.sum_prod_type]
    have e := outside a G C F h B A
    rw [← Matrix.mul_assoc,show F B = D * (B - T B) from rfl,
      ← Matrix.mul_assoc,id,Matrix.one_mul,Matrix.sub_mul] at e
    rw [sub_eq_iff_eq_add.mp e]
    congr 1
    simp only [T,LinearMap.sum_apply,LinearMap.smulRight_apply,Matrix.sum_mul,Matrix.smul_mul]
    simp_rw [sum_row]
    simp [l,r,w,rowLinearEquiv_apply])
  have low := Rank334.lower334_27 b.rotate.rotate
  have hc := G.ncard_add_ncard_compl
  rw [Nat.card_eq_fintype_card,hr] at hc
  rw [Fintype.card_sum,Set.fintypeCard_eq_ncard,Fintype.card_prod,Fintype.card_fin,
    Fintype.card_fin] at low
  unfold d at low
  omega

end
end Rect33

#print axioms Rect33.restore_many

