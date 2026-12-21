module

public import SymmetryKernel40

@[expose] public section

/-! The alternating equations are transposes of the reciprocal equations on three maps. -/
namespace Length39.Four.Chart
open Matrix Module MMRank Projection44 Rank38 Square39 Moving39 Rank344 Five39 High39 High39.Last
noncomputable section
variable {K H : Type*} [Field K] [AddCommGroup H] [Module K H] [FiniteDimensional K H]
variable {T : H →ₗ[K] P3 K →ₗ[K] V K}


abbrev Rect (K : Type*) [Field K] := P3 K →ₗ[K] V K

def symmSpace (T : H →ₗ[K] P3 K →ₗ[K] V K) : Submodule K (Rect K) where
  carrier := {C | ∀ h x y, C x ⬝ᵥ T h y = C y ⬝ᵥ T h x}
  add_mem' := by
    intro C D h k a x y
    rw [LinearMap.add_apply,LinearMap.add_apply,add_dotProduct,add_dotProduct,h a x y,k a x y]
  zero_mem' := by intros a x y;rw [LinearMap.zero_apply,LinearMap.zero_apply,zero_dotProduct,zero_dotProduct]
  smul_mem' := by
    intro c C h a x y
    rw [LinearMap.smul_apply,LinearMap.smul_apply,smul_dotProduct,smul_dotProduct,h a x y]

abbrev E (K : Type*) [Field K] := Pi.basisFun K (Fin 3)
abbrev W (K : Type*) [Field K] := V K × V K × V K

def term (T : H →ₗ[K] P3 K →ₗ[K] V K) (i j : Fin 3) : (P3 K →ₗ[K] H) →ₗ[K] V K :=
  (T.flip (E K j)).comp (LinearMap.applyₗ (E K i))

def alt (T : H →ₗ[K] P3 K →ₗ[K] V K) : (P3 K →ₗ[K] H) →ₗ[K] W K :=
  (term T 1 2 - term T 2 1).prod ((term T 2 0 - term T 0 2).prod (term T 0 1 - term T 1 0))

omit [FiniteDimensional K H] in
theorem valid (F : P3 K →ₗ[K] H) (h : F ∈ (alt T).ker) : Reciprocal T F := by
  have z := LinearMap.mem_ker.mp h
  have h01 : T (F (E K 0)) (E K 1) = T (F (E K 1)) (E K 0) :=
    sub_eq_zero.mp (congrArg (fun x => x.2.2) z)
  have h12 : T (F (E K 1)) (E K 2) = T (F (E K 2)) (E K 1) :=
    sub_eq_zero.mp (congrArg Prod.fst z)
  have h20 : T (F (E K 2)) (E K 0) = T (F (E K 0)) (E K 2) :=
    sub_eq_zero.mp (congrArg (fun x => x.2.1) z)
  have eq : T.comp F = (T.comp F).flip := by
    apply (E K).ext
    intro i
    apply (E K).ext
    intro j
    change T (F (E K i)) (E K j) = T (F (E K j)) (E K i)
    fin_cases i <;> fin_cases j <;> first | rfl | exact h01 | exact h01.symm | exact h12 | exact h12.symm | exact h20 | exact h20.symm
  exact fun x y => DFunLike.congr_fun (DFunLike.congr_fun eq x) y

def readDual : Rect K →ₗ[K] Dual K (W K) where
  toFun C := (dotProductBilin K K (C (E K 0))).coprod
    ((dotProductBilin K K (C (E K 1))).coprod (dotProductBilin K K (C (E K 2))))
  map_add' := by
    intro C D
    apply LinearMap.ext
    rintro ⟨x,y,z⟩
    simp only [LinearMap.coprod_apply,LinearMap.add_apply,map_add]
    abel
  map_smul' := by
    intro c C
    apply LinearMap.ext
    rintro ⟨x,y,z⟩
    simp only [LinearMap.coprod_apply,LinearMap.smul_apply,map_smul,smul_add,RingHom.id_apply]

theorem readDual_inj : Function.Injective (readDual (K:=K)) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro C h
  have e (x y z : V K) :
      C (E K 0) ⬝ᵥ x + (C (E K 1) ⬝ᵥ y + C (E K 2) ⬝ᵥ z) = 0 :=
    DFunLike.congr_fun h (x,y,z)
  apply (E K).ext
  intro i
  funext j
  fin_cases i
  · simpa using e (Pi.single j 1) 0 0
  · simpa using e 0 (Pi.single j 1) 0
  · simpa using e 0 0 (Pi.single j 1)

omit [FiniteDimensional K H] in
theorem orthogonal : (symmSpace T).map readDual ≤ (alt T).range.dualAnnihilator := by
  rintro _ ⟨C,hC,rfl⟩
  rw [Submodule.mem_dualAnnihilator]
  rintro _ ⟨F,rfl⟩
  change C (E K 0) ⬝ᵥ (T (F (E K 1)) (E K 2) - T (F (E K 2)) (E K 1)) +
    (C (E K 1) ⬝ᵥ (T (F (E K 2)) (E K 0) - T (F (E K 0)) (E K 2)) +
     C (E K 2) ⬝ᵥ (T (F (E K 0)) (E K 1) - T (F (E K 1)) (E K 0))) = 0
  rw [dotProduct_sub,dotProduct_sub,dotProduct_sub,hC _ (E K 0) (E K 2),
    hC _ (E K 0) (E K 1),hC _ (E K 1) (E K 2)]
  abel

theorem Triple.symm_size [IsAlgClosed K] (A : Triple T) :
    finrank K (symmSpace T) ≤ 4 := by
  have small := A.reciprocal_bound (alt T).ker valid
  have bound := Submodule.finrank_mono (orthogonal (T:=T))
  rw [← LinearMap.range_domRestrict,LinearMap.finrank_range_of_inj
    (fun _ _ e => Subtype.ext (readDual_inj e))] at bound
  have cost := (alt T).finrank_range_add_finrank_ker
  have price := Subspace.finrank_add_finrank_dualAnnihilator_eq (alt T).range
  rw [Module.finrank_linearMap,A.size,show finrank K (P3 K) = 3 by simp [P3]] at cost
  rw [show finrank K (W K) = 12 by simp [W,V]] at price
  omega

end
end Length39.Four.Chart
