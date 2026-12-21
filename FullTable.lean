module

public import AfterEqual

@[expose] public section

/-! Represent full second tests by matrices on the span of the
response values. -/
namespace High39
open Matrix Module MMRank Projection44 Rank38 Square39 Moving39 Rank344 Five39
noncomputable section
variable {K I : Type*} [Field K] [Fintype I]
variable {a : Square K I} {η : V K} {J : Chart K} {u : P3 K}
variable {S : Set (V K)} {f g r s : V K}

abbrev Table (a : Square K I) (η : V K) :=
  planeValues a η →ₗ[K] coordinateHyperplane η

def fullTable (a : Square K I) (η : V K) : fullZ a η →ₗ[K] Table a η where
  toFun z := (coordinateHyperplane η).subtype.leftInverse.comp
    ((LinearMap.applyₗ z).domRestrict (planeValues a η))
  map_add' := by
    intro z w
    apply LinearMap.ext
    intro T
    change (coordinateHyperplane η).subtype.leftInverse (T.val (z+w)) = _
    rw [map_add,map_add]
    rfl
  map_smul' := by
    intro c z
    apply LinearMap.ext
    intro T
    change (coordinateHyperplane η).subtype.leftInverse (T.val (c • z)) = _
    rw [map_smul,map_smul]
    rfl

theorem table_read (z : fullZ a η) (v x : V K) :
    (fullTable a η z (normalizedRead a η v x)).val = x ᵥ* realize a η z v := by
  let H := coordinateHyperplane η
  let y : H := ⟨_,(mem_matricesInto _ _).mp (realize_mem a η z v) ⟨x,rfl⟩⟩
  exact congrArg Subtype.val (LinearMap.leftInverse_apply_of_inj H.ker_subtype y)

def fromTable (a : Square K I) (η : V K) :
    V K →ₗ[K] Table a η →ₗ[K] M4 K where
  toFun v :=
    { toFun := fun B => rowLinearEquiv.symm
        ((coordinateHyperplane η).subtype.comp (B.comp (normalizedRead a η v)))
      map_add' := by intros;rw [LinearMap.add_comp,LinearMap.comp_add,map_add]
      map_smul' := by intros;rw [LinearMap.smul_comp,LinearMap.comp_smul,map_smul];rfl }
  map_add' := by
    intro v w
    apply LinearMap.ext
    intro B
    simp only [map_add,LinearMap.comp_add,LinearMap.add_apply]
    rfl
  map_smul' := by
    intro c v
    apply LinearMap.ext
    intro B
    simp only [map_smul,LinearMap.comp_smul,LinearMap.smul_apply,RingHom.id_apply]
    rfl

theorem table_row (v : V K) (B : Table a η) (x : V K) :
    x ᵥ* fromTable a η v B = (B (normalizedRead a η v x)).val := by
  rw [← vecMulLinear_apply,← rowLinearEquiv_apply]
  change rowLinearEquiv (rowLinearEquiv.symm
    ((coordinateHyperplane η).subtype.comp (B.comp (normalizedRead a η v)))) x = _
  rw [LinearEquiv.apply_symm_apply]
  rfl

theorem table_realize (v : V K) (z : fullZ a η) :
    fromTable a η v (fullTable a η z) = realize a η z v := by
  apply rowLinearEquiv.injective
  apply LinearMap.ext
  intro x
  rw [rowLinearEquiv_apply,rowLinearEquiv_apply,vecMulLinear_apply,vecMulLinear_apply,
    table_row,table_read]

theorem table_detect (prep : Prepared a η) (vn : r ≠ 0) (z : fullZ a η)
    (e : fromTable a η r (fullTable a η z) = 0) : z = 0 := by
  rw [table_realize] at e
  have prod := beta_realize a η z r
  rw [e,map_zero] at prod
  have hm := conductor_le_of_one_mem (B0 a η) _ prep.h1 z.property
  have h0 : words a η r ≠ 0 :=
    fun h => vn (words_injective _ _ prep.hη (h.trans (map_zero _).symm))
  exact Subtype.ext ((prep.hnz _ (words_mem a η r) _ hm prod.symm).resolve_left h0)

theorem table_inj (prep : Prepared a η) : Function.Injective (fullTable a η) := by
  obtain ⟨u,un⟩ := exists_ne (0 : V K)
  intro z w e
  exact sub_eq_zero.mp (table_detect prep un _ (by rw [map_sub,e,sub_self,map_zero]))

theorem label_pure (v : V K) (i : I) (φ : Dual K (planeValues a η)) (g : coordinateHyperplane η) :
    a.toCoefficients.beta (fromTable a η v (φ.smulRight g)) i =
      φ (normalizedRead a η v (middle a η i g)) := by
  let x := (dotProductEquiv K (Fin 4)).symm (φ.comp (normalizedRead a η v))
  have eval (p : V K) : p ⬝ᵥ x = φ (normalizedRead a η v p) :=
    (dotProduct_comm _ _).trans
      (DFunLike.congr_fun ((dotProductEquiv K (Fin 4)).apply_symm_apply
        (φ.comp (normalizedRead a η v))) p)
  have eq : fromTable a η v (φ.smulRight g) = vecMulVec x g.val := by
    apply rowLinearEquiv.injective
    apply LinearMap.ext
    intro p
    rw [rowLinearEquiv_apply,rowLinearEquiv_apply,vecMulLinear_apply,vecMulLinear_apply,
      table_row,vecMul_vecMulVec,eval]
    rfl
  rw [eq]
  change a.rotate.toCoefficients.alpha (hyperplaneInput x g.val).val i = _
  rw [Coefficients.alpha_hyperplaneInput_apply,dotProduct_mulVec]
  exact eval _

end
end High39
