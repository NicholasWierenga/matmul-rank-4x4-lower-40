module

public import FourLabels

@[expose] public section

/-! A pair of distinct basis directions vanishes at two labels.
When the product has dimension fifteen, the corresponding pair
equation costs at most thirteen dimensions. -/
namespace High39.Growth
open Matrix Module MMRank Projection44 Rank38 Square39 Moving39 Rank344 Five39
noncomputable section
variable {K I : Type*} [Field K] [Fintype I]
variable {M : Submodule K (I → K)}

variable (D : FourLabels M)
variable (B : Submodule K (I → K))

abbrev Layout (B : Submodule K (I → K)) := Fin 4 → B

def edge (i j : Fin 4) : Layout B →ₗ[K] (I → K) :=
  (LinearMap.mulLeft K (D.w i)).comp (B.subtype.comp (LinearMap.proj j)) -
  (LinearMap.mulLeft K (D.w j)).comp (B.subtype.comp (LinearMap.proj i))

omit [Fintype I] in
theorem edge_read (i j : Fin 4) (x : Layout B) :
    edge D B i j x = D.w i * (x j).val - D.w j * (x i).val := rfl

omit [Fintype I] in
theorem edge_mem (i j : Fin 4) (x : Layout B) :
    edge D B i j x ∈ M * B :=
  Submodule.sub_mem _ (Submodule.mul_mem_mul (D.mem i) (x j).property)
    (Submodule.mul_mem_mul (D.mem j) (x i).property)

variable (activeB : ∀ i, active B i) (dim : finrank K (M * B) = 15)
include activeB dim

theorem edge_cost (i j k l : Fin 4) (ki : k ≠ i) (kj : k ≠ j)
    (li : l ≠ i) (lj : l ≠ j) (kl : k ≠ l) : finrank K (edge D B i j).range ≤ 13 := by
  let E := M * B
  have hit (t : Fin 4) : ∃ y ∈ E, y (D.i t) ≠ 0 ∧ ∀ s ≠ t, y (D.i s) = 0 := by
    obtain ⟨z,hz,zn⟩ := activeB (D.i t)
    refine ⟨D.w t * z,Submodule.mul_mem_mul (D.mem _) hz,?_,?_⟩
    · rw [Pi.mul_apply,D.eval,ite_eq_left rfl,one_mul]
      exact zn
    intro s ne
    rw [Pi.mul_apply,D.eval,ite_eq_right ne,zero_mul]
  obtain ⟨v,hv,vn,_⟩ := hit k
  obtain ⟨w,hw,wn,h⟩ := hit l
  have d1 := dim_cut E (D.i k) ⟨v,hv,vn⟩
  have d2 := dim_cut (cut E (D.i k)) (D.i l) ⟨w,(mem_cut _ _ _).mpr ⟨hw,h k kl⟩,wn⟩
  have sub : (edge D B i j).range ≤ cut (cut E (D.i k)) (D.i l) := by
    rintro _ ⟨x,rfl⟩
    rw [mem_cut,mem_cut]
    refine ⟨⟨edge_mem D B _ _ _,?_⟩,?_⟩
    · rw [edge_read,Pi.sub_apply,Pi.mul_apply,Pi.mul_apply,D.eval,D.eval,ite_eq_right ki,ite_eq_right kj,
        zero_mul,zero_mul,sub_zero]
    rw [edge_read,Pi.sub_apply,Pi.mul_apply,Pi.mul_apply,D.eval,D.eval,ite_eq_right li,ite_eq_right lj,
      zero_mul,zero_mul,sub_zero]
  have high := Submodule.finrank_mono sub
  change finrank K E = 15 at dim
  omega

end
end High39.Growth
