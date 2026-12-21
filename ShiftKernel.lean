module

public import AtMostSeven39

@[expose] public section

/-! The flag argument depends on the image of the defect map.
Realize it with a five-dimensional kernel in order to reuse the
dimension-six flag proof. -/
namespace Length39
open Module MMRank Projection44 Moving39 High39 Matrix
noncomputable section
variable {K X Y : Type*} [Field K] [AddCommGroup X] [Module K X] [FiniteDimensional K X]
    [AddCommGroup Y] [Module K Y] [FiniteDimensional K Y]
variable (Q : X →ₗ[K] V K →ₗ[K] Y) {S : Set (V K)} {f v : V K}


abbrev Model := Q.range × (Fin 5 → K)

def shifted : Model Q →ₗ[K] V K →ₗ[K] Y := Q.range.subtype.comp (LinearMap.fst K _ _)

omit [FiniteDimensional K X] [FiniteDimensional K Y] in
theorem image_shift : (shifted Q).range = Q.range := by
  apply le_antisymm
  · rintro _ ⟨⟨u,_⟩,rfl⟩
    exact u.property
  exact fun y hy => ⟨(⟨y,hy⟩,0),rfl⟩

theorem kernel_shift : finrank K (shifted Q).ker = 5 := by
  let _ : AddCommGroup Q.range := Submodule.addCommGroup (R:=K) (M:=V K →ₗ[K] Y) _
  have d := (shifted Q).finrank_range_add_finrank_ker
  rw [image_shift,Module.finrank_prod,Module.finrank_fintype_fun_eq_card,
    Fintype.card_fin] at d
  exact Nat.add_left_cancel d

omit [FiniteDimensional K X] [FiniteDimensional K Y] in
theorem fibre_shift (f : V K) :
    (fibre (K:=K) (X:=Model Q) (Y:=Y) (shifted Q) f).map (shifted Q) =
      (fibre Q f).map Q := by
  apply le_antisymm
  · rintro _ ⟨⟨⟨_,x,rfl⟩,_⟩,hx,rfl⟩
    exact ⟨x,hx,rfl⟩
  rintro _ ⟨x,hx,rfl⟩
  exact ⟨(⟨Q x,x,rfl⟩,0),hx,rfl⟩

omit [FiniteDimensional K X] [FiniteDimensional K Y] in
theorem generated_shift (S : Set (V K)) :
    (generated (K:=K) (X:=Model Q) (Y:=Y) (shifted Q) S).map (shifted Q) =
      (generated Q S).map Q := by
  unfold generated
  rw [Submodule.map_iSup,Submodule.map_iSup]
  exact iSup_congr (fun i => fibre_shift Q i.val)

omit [FiniteDimensional K X] [FiniteDimensional K Y] in
theorem values_shift (v f : V K) :
    values (K:=K) (X:=Model Q) (Y:=Y) (shifted Q) v f = values Q v f := by
  have e := congrArg (Submodule.map (LinearMap.applyₗ v : (V K →ₗ[K] Y) →ₗ[K] Y)) (fibre_shift Q f)
  rw [← Submodule.map_comp,← Submodule.map_comp] at e
  exact e

omit [FiniteDimensional K X] [FiniteDimensional K Y] in
theorem span_shift (v : V K) (S : Set (V K)) :
    valueSpan (K:=K) (X:=Model Q) (Y:=Y) (shifted Q) v S = valueSpan Q v S := by
  have e := congrArg (Submodule.map (LinearMap.applyₗ v : (V K →ₗ[K] Y) →ₗ[K] Y)) (generated_shift Q S)
  rw [← Submodule.map_comp,← Submodule.map_comp] at e
  exact e

theorem size_shift (S : Set (V K)) (ne : S.Nonempty) :
    finrank K (generated (K:=K) (X:=Model Q) (Y:=Y) (shifted Q) S) + finrank K Q.ker =
      finrank K (generated Q S) + 5 := by
  let _ : AddCommGroup Q.range := Submodule.addCommGroup (R:=K) (M:=V K →ₗ[K] Y) _
  obtain ⟨f,hf⟩ := ne
  have sum := count_kernel Q (generated Q S)
  have model := count_kernel (K:=K) (X:=Model Q) (Z:=V K →ₗ[K] Y)
    (shifted Q) (generated (K:=K) (X:=Model Q) (Y:=Y) (shifted Q) S)
  rw [inf_eq_right.mpr ((defect_core Q f).trans (fibre_in _ _ hf))] at sum
  have sub : (shifted Q).ker ≤ generated (K:=K) (X:=Model Q) (Y:=Y) (shifted Q) S :=
    (defect_core (K:=K) (X:=Model Q) (Y:=Y) (shifted Q) f).trans
      (fibre_in (K:=K) (X:=Model Q) (Y:=Y) _ _ hf)
  rw [inf_eq_right.mpr sub,kernel_shift,generated_shift] at model
  omega

end
end Length39
