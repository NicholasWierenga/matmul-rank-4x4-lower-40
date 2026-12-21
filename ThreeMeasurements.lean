module

public import PureTest

@[expose] public section

/-! A middle coefficient of restricted rank at least two supplies
three independent equations on full tables. If h belongs to the
coefficient kernel, these equations also vanish on all pure h-tables. -/
namespace High39
open Matrix Module MMRank Projection44 Rank38 Square39 Moving39 Rank344 Five39
noncomputable section
variable {K I : Type*} [Field K] [Fintype I]
variable {a : Square K I} {η : V K} {J : Chart K} {u : P3 K}
variable {S : Set (V K)} {f g r s : V K}

def measurement (a : Square K I) (η : V K) (i : I) :
    V K →ₗ[K] Dual K (Table a η) :=
  (((LinearMap.proj i).comp a.toCoefficients.beta).compRight K).comp (fromTable a η)

abbrev cutRows (a : Square K I) (η : V K) (i : I) :=
  ((LinearMap.proj i).comp (words a η)).ker

theorem measurement_inj (prep : Prepared a η) (many : 7 ≤ finrank K (fullZ a η))
    (i : I) (hi : 2 ≤ finrank K (middle a η i).range) :
    Function.Injective (measurement a η i) := by
  let _ : AddCommGroup (planeValues a η) := Submodule.addCommGroup (R:=K) (M:=FullOutput a η) _
  intro v w e
  apply sub_eq_zero.mp
  let u := v-w
  have z : measurement a η i u = 0 := by unfold u;rw [map_sub,e,sub_self]
  by_contra un
  have sub : (middle a η i).range ≤ (response a η u).ker := by
    rw [← normal_kernel]
    rintro _ ⟨g,rfl⟩
    by_contra out
    obtain ⟨φ,ne,_⟩ := Submodule.exists_le_ker_of_notMem
      (show normalizedRead a η u (middle a η i g) ∉ (⊥ : Submodule K (planeValues a η)) from out)
    apply ne
    rw [← label_pure]
    exact DFunLike.congr_fun z (φ.smulRight g)
  have bad := hi.trans ((Submodule.finrank_mono sub).trans (cap_ker prep many u un))
  omega

theorem three_measurements (prep : Prepared a η) (many : 7 ≤ finrank K (fullZ a η))
    (i : I) (hi : 2 ≤ finrank K (middle a η i).range)
    (h : coordinateHyperplane η) (hz : middle a η i h = 0) :
    3 + finrank K ↥((fullTable a η).range ⊔ (onlyRow a η h).range : Submodule K (Table a η)) ≤
      finrank K (Table a η) := by
  let _ : AddCommGroup (planeValues a η) := Submodule.addCommGroup (R:=K) (M:=FullOutput a η) _
  let _ : AddCommGroup (Table a η) := LinearMap.addCommGroup
  let T := (measurement a η i).domRestrict (cutRows a η i)
  have inj : Function.Injective T := fun _ _ e => Subtype.ext (measurement_inj prep many i hi e)
  let P := (fullTable a η).range ⊔ (onlyRow a η h).range
  have le : T.range ≤ P.dualAnnihilator := by
    rintro _ ⟨v,rfl⟩
    rw [Submodule.mem_dualAnnihilator]
    intro M hm
    obtain ⟨_,⟨z,rfl⟩,_,⟨φ,rfl⟩,rfl⟩ := Submodule.mem_sup.mp hm
    rw [map_add]
    change a.toCoefficients.beta (fromTable a η v.val (fullTable a η z)) i +
      a.toCoefficients.beta (fromTable a η v.val (φ.smulRight h)) i = 0
    rw [table_realize,beta_realize,Pi.mul_apply,show words a η v.val i = 0 from v.property,
      zero_mul,label_pure,hz,map_zero,map_zero,zero_add]
  have lo := Submodule.finrank_mono le
  rw [LinearMap.finrank_range_of_inj inj] at lo
  have d := Subspace.finrank_add_finrank_dualAnnihilator_eq (K:=K) (V:=Table a η) P
  let f := (LinearMap.proj i).comp (words a η)
  have c := f.finrank_range_add_finrank_ker
  have e := f.range.finrank_le
  rw [finrank_self] at e
  rw [show finrank K (V K) = 4 by simp [V]] at c
  change finrank K f.ker ≤ _ at lo
  change 3 + finrank K P ≤ _
  omega

end
end High39
