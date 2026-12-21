module

public import ProjectionShape

@[expose] public section

/-! A functional on a two-dimensional image can be represented by
a single tensor factor whenever the source dimension exceeds the
target dimension. -/
namespace Square39
open Module
noncomputable section
variable {K Z T : Type*} [Field K]
  [AddCommGroup Z] [Module K Z] [FiniteDimensional K Z]
  [AddCommGroup T] [Module K T] [FiniteDimensional K T]

theorem two_factor (Y : Submodule K (Z →ₗ[K] T)) (dy : finrank K Y = 2)
    (sz : finrank K T < finrank K Z) (φ : (Z →ₗ[K] T) →ₗ[K] K)
    (reg : ∀ z : Z, (∀ q ∈ Y, q z = 0) → z = 0)
    (nz : ∃ q ∈ Y, φ q ≠ 0) :
    ∃ z : Z, ∃ g : T, g ≠ 0 ∧ ∀ q ∈ Y, q z = φ q • g := by
  obtain ⟨y,hy,hn⟩ := nz
  have yn : y ≠ 0 := fun e => hn (by rw [e,map_zero])
  have extra : ¬ Y ≤ Submodule.span K {y} := by
    intro le
    have d := Submodule.finrank_mono le
    rw [dy,finrank_span_singleton yn] at d
    omega
  obtain ⟨q,hq,out⟩ := Set.not_subset.mp extra
  have eq : Submodule.span K {y} ⊔ Submodule.span K {q} = Y := by
    apply Submodule.eq_of_le_of_finrank_le
    · exact sup_le ((Submodule.span_singleton_le_iff_mem _ _).mpr hy)
        ((Submodule.span_singleton_le_iff_mem _ _).mpr hq)
    rw [Submodule.finrank_sup_span_singleton out,finrank_span_singleton yn,dy]
  let L := q - (φ q * (φ y)⁻¹) • y
  have nz : L.ker ≠ ⊥ := fun he =>
    sz.not_ge (LinearMap.finrank_le_finrank_of_injective (LinearMap.ker_eq_bot.mp he))
  obtain ⟨z,hz,zn⟩ := L.ker.ne_bot_iff.mp nz
  let g := (φ y)⁻¹ • y z
  have y0 : y z = φ y • g := (smul_inv_smul₀ hn _).symm
  have q0 : q z = φ q • g := by
    change q z - (φ q * (φ y)⁻¹) • y z = 0 at hz
    rw [sub_eq_zero,mul_smul] at hz
    exact hz
  have all (p : Z →ₗ[K] T) (hp : p ∈ Y) : p z = φ p • g := by
    rw [← eq] at hp
    obtain ⟨r,hr,t,ht,rfl⟩ := Submodule.mem_sup.mp hp
    obtain ⟨a,rfl⟩ := Submodule.mem_span_singleton.mp hr
    obtain ⟨b,rfl⟩ := Submodule.mem_span_singleton.mp ht
    rw [LinearMap.add_apply,LinearMap.smul_apply,LinearMap.smul_apply,y0,q0,
      map_add,map_smul,map_smul,add_smul,smul_eq_mul,smul_eq_mul,mul_smul,mul_smul]
  exact ⟨z,g,fun h => zn (reg z (fun p hp => by rw [all p hp,h,smul_zero])),all⟩

end
end Square39
