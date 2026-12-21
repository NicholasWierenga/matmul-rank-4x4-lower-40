module

public import NoFixed344

@[expose] public section

/-! If two independent diagonal readings occur, their joint map
surjects onto two copies of the three-space. At dimension six this
would leave a two-dimensional evaluation kernel. -/
namespace Rect33
open Matrix Module MMRank Projection44 Rank344 Rank39
noncomputable section
variable {K X : Type*} [Field K]
  [AddCommGroup X] [Module K X] [FiniteDimensional K X]

theorem two_coordinates (s t : V K) (sn : s ≠ 0) (out : t ∉ Submodule.span K {s}) :
    ∃ x y : V K, s ⬝ᵥ x = 1 ∧ t ⬝ᵥ x = 0 ∧ s ⬝ᵥ y = 0 ∧ t ⬝ᵥ y = 1 := by
  obtain ⟨x,hx⟩ := exists_dotProduct_eq_one _ sn
  have sx : s ⬝ᵥ x = 1 := (dotProduct_comm _ _).trans hx
  obtain ⟨f,fn,sub⟩ := Submodule.exists_le_ker_of_notMem out
  let y := (dotProductEquiv K (Fin 4)).symm f
  have ev (v : V K) : v ⬝ᵥ y = f v :=
    (dotProduct_comm _ _).trans (DFunLike.congr_fun ((dotProductEquiv K (Fin 4)).apply_symm_apply f) v)
  let w := (f t)⁻¹ • y
  have sw : s ⬝ᵥ w = 0 := by
    unfold w
    rw [dotProduct_smul,ev,LinearMap.mem_ker.mp (sub (Submodule.mem_span_singleton_self _)),smul_zero]
  have tw : t ⬝ᵥ w = 1 := by
    unfold w
    rw [dotProduct_smul,ev,smul_eq_mul,inv_mul_cancel₀ fn]
  exact ⟨x-(t ⬝ᵥ x) • w,w,by rw [dotProduct_sub,dotProduct_smul,sx,sw,smul_zero,sub_zero],
    by rw [dotProduct_sub,dotProduct_smul,tw,smul_eq_mul,mul_one,sub_self],sw,tw⟩

theorem two_diagonals (B : Three K →ₗ[K] V K →ₗ[K] X)
    (cap : ∀ v, v ≠ 0 → finrank K (B v).ker ≤ 1)
    (f g : X →ₗ[K] Three K) (s t : V K)
    (es : ∀ u x, f (B u x) = (s ⬝ᵥ x) • u)
    (et : ∀ u x, g (B u x) = (t ⬝ᵥ x) • u)
    (sn : s ≠ 0) (out : t ∉ Submodule.span K {s}) (size : finrank K X ≤ 6) : False := by
  obtain ⟨x,y,sx,tx,sy,ty⟩ := two_coordinates s t sn out
  let q := f.prod g
  have sur : Function.Surjective q := by
    rintro ⟨u,v⟩
    refine ⟨B u x + B v y,?_⟩
    simp [q,es,et,sx,tx,sy,ty]
  have d := LinearMap.finrank_le_finrank_of_surjective sur
  have eq : finrank K (Three K × Three K) = 6 := by simp [Three,Module.finrank_prod]
  have inj := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (le_antisymm (size.trans_eq eq.symm) d)).mpr sur
  let r := (dotProductBilin K K s).prod (dotProductBilin K K t)
  obtain ⟨u,un⟩ := exists_ne (0 : Three K)
  have sub : r.ker ≤ (B u).ker := by
    intro z hz
    have sz : s ⬝ᵥ z = 0 := congrArg Prod.fst (LinearMap.mem_ker.mp hz)
    have tz : t ⬝ᵥ z = 0 := congrArg Prod.snd (LinearMap.mem_ker.mp hz)
    apply LinearMap.mem_ker.mpr
    apply inj
    rw [map_zero]
    simp [q,es,et,sz,tz]
  have hi := (Submodule.finrank_mono sub).trans (cap u un)
  have lo := r.finrank_range_add_finrank_ker
  have rank := r.range.finrank_le
  rw [Module.finrank_prod,finrank_self] at rank
  rw [show finrank K (V K) = 4 by simp [V]] at lo
  omega

end
end Rect33

#print axioms Rect33.two_diagonals
