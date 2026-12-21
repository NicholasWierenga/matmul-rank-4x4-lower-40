module

public import Mix334
public import Axis334

@[expose] public section

/-! A rank-two pair on an axis gives a single linear dependence
on the alternating test variable. The pencil parameter then maps
injectively to operators. -/
namespace Rank334
open MMRank Matrix Module Rank344
noncomputable section
variable {K I : Type*} [Field K] [Fintype I]
variable (a : Alg K I) (L : PencilSpace K) (i : I) (v : P K) (r : Axis a L i v)

include r

theorem axis_zero (D : Col K) (hd : D ∈ L.space) (x : P K) (hx : x ⬝ᵥ v = 0) :
    mix a i x D = 0 := by
  apply LinearMap.ext
  intro y
  have vy : v ⬝ᵥ (a.U i *ᵥ y) = 0 := by
    change a.U i *ᵥ y ∈ (dotProductBilin K K v).ker
    rw [← r.image]
    exact ⟨y,rfl⟩
  have zero : v ⨯₃ (x ⨯₃ (a.U i *ᵥ y)) = 0 := by
    rw [cross_cross_eq_smul_sub_smul',vy,hx,zero_smul,zero_smul,sub_zero]
  obtain ⟨c,hc⟩ := Submodule.mem_span_singleton.mp (wedge_mem _ _ r.nonzero zero)
  change rowMap D (a.V i) (x ⨯₃ (a.U i *ᵥ y)) = 0
  rw [← hc,map_smul,r.missing D hd,smul_zero]

variable (t : P K) (ht : t ⬝ᵥ v = 1)
include ht

theorem axis_scale (D : Col K) (hd : D ∈ L.space) (x : P K) :
    mix a i x D = (x ⬝ᵥ v) • mix a i t D := by
  let c := x ⬝ᵥ v
  have z : (x - c • t) ⬝ᵥ v = 0 := by rw [sub_dotProduct,smul_dotProduct,ht,smul_eq_mul,mul_one,sub_self]
  have zero := axis_zero a L i v r D hd _ z
  apply LinearMap.ext
  intro y
  have e : rowMap D (a.V i) ((x - c • t) ⨯₃ (a.U i *ᵥ y)) = 0 :=
    DFunLike.congr_fun zero y
  rw [map_sub,map_smul,LinearMap.sub_apply,LinearMap.smul_apply,map_sub,map_smul,
    sub_eq_zero] at e
  exact e

theorem axis_range (D : Col K) (hd : D ∈ L.space) :
    (mix a i t D).range = (rowMap D (a.V i)).range := by
  apply le_antisymm (LinearMap.range_comp_le_range _ _)
  rintro _ ⟨x,rfl⟩
  have hm : (x ⨯₃ v) ∈ (a.U i).mulVecLin.range := by
    rw [r.image]
    exact dot_cross_self _ _
  obtain ⟨y,hy⟩ := hm
  refine ⟨y,?_⟩
  change rowMap D (a.V i) (t ⨯₃ ((a.U i).mulVecLin y)) = _
  rw [hy,cross_cross_eq_smul_sub_smul',ht,one_smul,map_sub,map_smul,r.missing D hd,
    smul_zero,sub_zero]

theorem axis_nonzero (b : Both a i) (D : Col K) (hd : D ∈ L.space) (dn : D ≠ 0) :
    mix a i t D ≠ 0 := by
  intro zero
  have eq := axis_range a L i v r t ht D hd
  rw [zero,LinearMap.range_zero,eq_comm,LinearMap.range_eq_bot] at eq
  have sub : D.range ≤ (a.V i).mulVecLin.ker := by
    rintro _ ⟨x,rfl⟩
    exact DFunLike.congr_fun eq x
  have d := Submodule.finrank_mono sub
  rw [LinearMap.finrank_range_of_inj (L.inj D hd dn),show finrank K (P K) = 3 by simp [P]] at d
  have rk := (a.V i).mulVecLin.finrank_range_add_finrank_ker
  rw [show finrank K (a.V i).mulVecLin.range = 2 from b.right,
    show finrank K (S K) = 4 by simp [S]] at rk
  have eq : finrank K (a.V i).mulVecLin.ker = 2 := by omega
  exact (by decide : ¬ 3 ≤ 2) (d.trans eq.le)

end
end Rank334

#print axioms Rank334.axis_nonzero
#print axioms Rank334.axis_scale
