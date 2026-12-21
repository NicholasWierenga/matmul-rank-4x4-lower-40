module

public import KernelSpecialization

@[expose] public section

/-! Linear constraint matrices for the two conductors as the chart
varies. A separate linear map records the products with the fixed
full first conductor. -/
namespace Square39
open Matrix Module MMRank Projection44
noncomputable section
variable {K I : Type*} [Field K] [Fintype I]
variable (a : Square K I)

variable (η : V K) (J B : Chart K)

theorem word_add (u : P3 K) :
    word a η (J+B) u = word a η J u + word a η B u := by
  rw [word_spec,vecMul_add,vecMulVec_add,map_add,word_spec,word_spec]

theorem word_smul (t : K) (u : P3 K) :
    word a η (t • J) u = t • word a η J u := by
  rw [word_spec,vecMul_smul,vecMulVec_smul,map_smul,word_spec]

def constraint (N : Submodule K (I → K)) :
    Chart K →ₗ[K] (I → K) →ₗ[K] P3 K →ₗ[K] ((I → K) ⧸ N) where
  toFun J :=
    { toFun z := N.mkQ.comp ((LinearMap.mulRight K z).comp (word a η J))
      map_add' := by
        intro z w
        apply LinearMap.ext
        intro u
        change N.mkQ (word a η J u * (z+w)) = N.mkQ (word a η J u * z) + N.mkQ (word a η J u*w)
        rw [mul_add,map_add]
      map_smul' := by
        intro t z
        apply LinearMap.ext
        intro u
        change N.mkQ (word a η J u * (t • z)) = t • N.mkQ (word a η J u*z)
        rw [mul_smul_comm,map_smul] }
  map_add' := by
    intro J B
    apply LinearMap.ext
    intro z
    apply LinearMap.ext
    intro u
    change N.mkQ (word a η (J+B) u*z) = N.mkQ (word a η J u*z) + N.mkQ (word a η B u*z)
    rw [word_add,add_mul,map_add]
  map_smul' := by
    intro t J
    apply LinearMap.ext
    intro z
    apply LinearMap.ext
    intro u
    change N.mkQ (word a η (t • J) u*z) = t • N.mkQ (word a η J u*z)
    rw [word_smul,smul_mul_assoc,map_smul]

theorem constraint_ker (N : Submodule K (I → K)) :
    (constraint a η N J).ker = conductor N (M3 a η J) := by
  ext z
  rw [LinearMap.mem_ker,mem_conductor]
  constructor
  · rintro h _ ⟨u,rfl⟩
    exact (Submodule.Quotient.mk_eq_zero N).mp (DFunLike.congr_fun h u)
  · intro h
    exact LinearMap.ext (fun u => (Submodule.Quotient.mk_eq_zero N).mpr (h _ ⟨u,rfl⟩))

def starMap :
    Chart K →ₗ[K] (Fin 3 → Rank344.D a η) →ₗ[K] (I → K) where
  toFun J :=
    { toFun x := ∑ j, word a η J (Pi.single j 1) * (x j).val
      map_add' := by
        intro x y
        simp only [Pi.add_apply,Submodule.coe_add,mul_add,Finset.sum_add_distrib]
      map_smul' := by
        intro t x
        simp only [Pi.smul_apply,Submodule.coe_smul_of_tower,mul_smul_comm,
          RingHom.id_apply,Finset.smul_sum] }
  map_add' := by
    intro J B
    apply LinearMap.ext
    intro x
    simp only [LinearMap.coe_mk,AddHom.coe_mk,LinearMap.add_apply,word_add,
      add_mul,Finset.sum_add_distrib]
  map_smul' := by
    intro t J
    apply LinearMap.ext
    intro x
    simp only [LinearMap.coe_mk,AddHom.coe_mk,LinearMap.smul_apply,word_smul,
      smul_mul_assoc,RingHom.id_apply,Finset.smul_sum]

theorem star_range : (starMap a η J).range = M3 a η J * Rank344.D a η := by
  apply le_antisymm
  · rintro _ ⟨x,rfl⟩
    change (∑ j, word a η J (Pi.single j 1) * (x j).val) ∈ M3 a η J * Rank344.D a η
    apply Submodule.sum_mem
    intro j _
    exact Submodule.mul_mem_mul ⟨_,rfl⟩ (x j).property
  apply Submodule.mul_le.mpr
  rintro _ ⟨u,rfl⟩ d hd
  let y : Fin 3 → Rank344.D a η := fun j => u j • (⟨d,hd⟩ : Rank344.D a η)
  refine ⟨y,?_⟩
  change (∑ j, word a η J (Pi.single j 1) * (u j • d)) = word a η J u * d
  have eq : ∑ j, u j • (Pi.single j 1 : P3 K) = u := by
    funext i
    simp [Finset.sum_apply,Pi.single_apply]
  simp_rw [mul_smul_comm,← smul_mul_assoc,← map_smul]
  rw [← Finset.sum_mul,← map_sum,eq]

theorem star_exception [Infinite K] (atJ : M3 a η J * Rank344.D a η = Rank344.E a η) :
    Set.Finite {t : K | M3 a η (B-t • J) * Rank344.D a η ≠ Rank344.E a η} := by
  apply (Rank38.finite_drop (starMap a η J) (starMap a η B)).subset
  intro t ht
  change finrank K (starMap a η B - t • starMap a η J).range <
    finrank K (starMap a η J).range
  rw [← map_smul,← map_sub,star_range,star_range,atJ]
  by_contra! h
  apply ht
  apply Submodule.eq_of_le_of_finrank_le _ h
  exact Submodule.mul_le.mpr (fun _ hm _ hd => Submodule.mul_mem_mul (M_sub _ _ _ hm) hd)

end
end Square39
