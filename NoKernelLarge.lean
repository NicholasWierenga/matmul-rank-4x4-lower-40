module

public import ThreeMeasurements

@[expose] public section

/-! When the full response span is a four-space and the conductor
has dimension at least seven, every restricted middle coefficient
of rank at least two is injective. -/
namespace High39
open Matrix Module MMRank Projection44 Rank38 Square39 Moving39 Rank344 Five39
noncomputable section
variable {K I : Type*} [Field K] [Fintype I]
variable {a : Square K I} {η : V K} {J : Chart K} {u : P3 K}
variable {S : Set (V K)} {f g r s : V K}

variable [IsAlgClosed K]

theorem no_kernel_large (prep : Prepared a η) (many : 7 ≤ finrank K (fullZ a η))
    (dim : finrank K (planeValues a η) = 4)
    (i : I) (hi : 2 ≤ finrank K (middle a η i).range)
    (h : coordinateHyperplane η) (hz : middle a η i h = 0) : h = 0 := by
  by_contra hn
  let _ : AddCommGroup (planeValues a η) := Submodule.addCommGroup (R:=K) (M:=FullOutput a η) _
  let _ : AddCommGroup (Table a η) := LinearMap.addCommGroup
  let Z := (fullTable a η).range
  let E := onlyRow a η h
  have ee : (Z ⊓ E.range : Submodule K (Table a η)) = (allowed a η h).map E := by
    apply le_antisymm
    · rintro _ ⟨h₀,⟨ℓ,rfl⟩⟩
      exact ⟨ℓ,h₀,rfl⟩
    rintro _ ⟨ℓ,hℓ,rfl⟩
    exact ⟨hℓ,⟨ℓ,rfl⟩⟩
  have bound := (Submodule.finrank_map_le E (allowed a η h)).trans (one_row_bound prep hn)
  have dz : finrank K Z = finrank K (fullZ a η) := LinearMap.finrank_range_of_inj (table_inj prep)
  have de : finrank K E.range = 4 := by
    have inj : Function.Injective E := pure_inj hn
    rw [LinearMap.finrank_range_of_inj inj,Subspace.dual_finrank_eq,dim]
  have eq := Submodule.finrank_sup_add_finrank_inf_eq (K:=K) (V:=Table a η) Z E.range
  rw [ee,dz,de] at eq
  have lo := three_measurements prep many i hi h hz
  have dt : finrank K (Table a η) = 12 := by
    unfold Table
    rw [Module.finrank_linearMap K K (planeValues a η) (coordinateHyperplane η),dim,
      show finrank K (coordinateHyperplane η) = 3 from Nat.add_right_cancel (hyper_dim _ prep.hη)]
  change 3 + finrank K ↥(Z ⊔ E.range : Submodule K (Table a η)) ≤ finrank K (Table a η) at lo
  rw [dt] at lo
  have small : finrank K (fullZ a η) + 4 ≤ 9 + 1 := by
    rw [← eq]
    exact Nat.add_le_add (show finrank K ↥(Z ⊔ E.range : Submodule K (Table a η)) ≤ 9 by omega) bound
  omega

theorem upper_seven (prep : Prepared a η) (thin : Thin a η)
    (dim : finrank K (planeValues a η) = 4) :
    finrank K (fullZ a η) ≤ 7 := by
  by_contra! high
  let F := coordinateHyperplane η
  let _ : AddCommGroup (planeValues a η) := Submodule.addCommGroup (R:=K) (M:=FullOutput a η) _
  have df : finrank K F = 3 := Nat.add_right_cancel (hyper_dim _ prep.hη)
  obtain ⟨i,hi⟩ := thin_select thin ⊤ (by rw [finrank_top];exact (show 2 ≤ finrank K F by omega))
  rw [Submodule.map_top] at hi
  let P := (LinearMap.proj i).domRestrict (fullZ a η)
  let H := P.ker.map (fullTable a η)
  have dh : 7 ≤ finrank K H := by
    unfold H
    rw [← (Submodule.equivMapOfInjective _ (table_inj prep) _).finrank_eq]
    have d := P.finrank_range_add_finrank_ker
    have t := P.range.finrank_le
    rw [finrank_self] at t
    omega
  obtain ⟨h,hn,ℓ,ln,z,hz,e⟩ := seven_contains (K:=K) (Y:=planeValues a η) (F:=F) dim df H dh
  have killed := pure_killed prep hn ℓ ln z e i hz
  exact hn (no_kernel_large prep (by omega) dim i hi h killed)

theorem at_least_four (prep : Prepared a η)
    (high : 7 ≤ finrank K (fullZ a η)) : 4 ≤ finrank K (planeValues a η) := by
  by_contra! small
  let _ : AddCommGroup (planeValues a η) := Submodule.addCommGroup (R:=K) (M:=FullOutput a η) _
  have good (v : V K) (vn : v ≠ 0) : 3 ≤ finrank K (normalizedRead a η v).range := by
    have d := LinearMap.finrank_range_add_finrank_ker (K:=K) (V:=V K) (V₂:=planeValues a η)
      (normalizedRead a η v)
    rw [normal_kernel,show finrank K (V K) = 4 by simp [V]] at d
    have h := cap_ker prep high v vn
    omega
  have onto (v : V K) (vn : v ≠ 0) : Function.Surjective (normalizedRead a η v) :=
    LinearMap.range_eq_top.mp (Submodule.eq_top_of_finrank_eq
      (le_antisymm (Submodule.finrank_le _) ((Nat.le_of_lt_succ small).trans (good v vn))))
  have bad := not_onto_small (K:=K) (X:=V K) (W:=planeValues a η) (normalizedRead a η) onto
  obtain ⟨v,vn⟩ := exists_ne (0 : V K)
  have lo := (good v vn).trans (Submodule.finrank_le _)
  omega

end
end High39
