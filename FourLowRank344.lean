module

public import FourGeneric344

@[expose] public section

namespace Rect33.Low.Four
open Matrix Module MMRank Projection44 Rank344 Rank39
noncomputable section
open scoped Classical
variable {K I : Type*} [Field K] [Fintype I]
variable {a : Rect K I} {η : V K}


namespace Gen
variable {W : Type*} [AddCommGroup W] [Module K W] [FiniteDimensional K W]
  {E : Submodule K W} {T U : V K →ₗ[K] W}

def Fits (T : V K →ₗ[K] W) (η : V K) (E : Submodule K W) :=
  ∀ z, z ⬝ᵥ η = 0 → T z ∈ E

structure Cut (T : V K →ₗ[K] W) (η : V K) (E : Submodule K W) : Prop where
  fits : Fits T η E
  lost : ¬ T.range ≤ E

omit [FiniteDimensional K W] in
theorem Cut.exact (c : Cut T η E) (z) (hz : T z ∈ E) : z ⬝ᵥ η = 0 := by
  by_contra ne
  apply c.lost
  rintro _ ⟨x,rfl⟩
  let b := (x ⬝ᵥ η) / (z ⬝ᵥ η)
  have h := c.fits (x - b • z) (by
    rw [sub_dotProduct,smul_dotProduct,smul_eq_mul,show b * _ = _ from div_mul_cancel₀ _ ne,sub_self])
  rw [map_sub,map_smul] at h
  exact (E.sub_mem_iff_left (E.smul_mem b hz)).mp h

omit [FiniteDimensional K W] in
theorem preserved (T : V K →ₗ[K] W) :
    Gen (fun η => ∀ E, Cut T η E → Function.Injective T) := by
  by_cases inj : Function.Injective T
  · exact pure (fun _ _ _ => inj)
  obtain ⟨x,hx,xn⟩ := T.ker.ne_bot_iff.mp (mt LinearMap.ker_eq_bot.mp inj)
  apply (nonzero x).mono
  intro y h E c
  exact (xn (h (c.exact _ (by rw [LinearMap.mem_ker.mp hx];exact E.zero_mem)))).elim

omit [FiniteDimensional K W] in
theorem Cut.three (c : Cut T η E) (inj : Function.Injective T) :
    3 ≤ finrank K (E ⊓ T.range : Submodule K W) := by
  let F := coordinateHyperplane η
  have sub : F.map T ≤ E ⊓ T.range := by
    rintro _ ⟨v,hv,rfl⟩
    exact ⟨c.fits v ((dotProduct_comm _ _).trans hv),⟨v,rfl⟩⟩
  have ne : η ≠ 0 := by
    intro e
    apply c.lost
    rintro _ ⟨v,rfl⟩
    exact c.fits v (by rw [e,dotProduct_zero])
  have d : finrank K F = 3 := Nat.add_right_cancel (hyper_dim η ne)
  have b := Submodule.finrank_mono sub
  rwa [← (Submodule.equivMapOfInjective _ inj _).finrank_eq,d] at b

theorem Cut.modulo (c : Cut T η E) (inj : Function.Injective T)
    (low : finrank K E ≤ 4) :
    finrank K (E.map T.range.mkQ) ≤ 1 := by
  let f := T.range.mkQ.domRestrict E
  have sub : E ⊓ T.range ≤ f.ker.map E.subtype := by
    intro x hx
    exact ⟨⟨x,hx.1⟩,(Submodule.Quotient.mk_eq_zero _).mpr hx.2,rfl⟩
  have h := (c.three inj).trans (Submodule.finrank_mono sub)
  rw [Submodule.finrank_map_subtype_eq] at h
  have d := f.finrank_range_add_finrank_ker
  rw [← LinearMap.range_domRestrict]
  change finrank K f.range ≤ 1
  omega

theorem near (T U : V K →ₗ[K] W) :
    Gen (fun η => ∀ E : Submodule K W, finrank K E ≤ 4 → Cut T η E → Fits U η E →
      ∃ r : K, finrank K (U - r • T).range ≤ 1) := by
  let D := T.range.mkQ.comp U
  let A := T.leftInverse.comp U
  have size : Gen (fun y => ∀ E : Submodule K W, finrank K E ≤ 4 → Cut T y E → Fits U y E →
      3 ≤ finrank K D.ker) := by
    apply ((preserved T).both (preserved D)).mono
    intro y good E small loss fit
    have inj := good.1 E loss
    have bound := loss.modulo inj small
    have sub : D.range ≤ E.map T.range.mkQ := by
      by_contra bad
      have full := good.2 _ (show Cut D y (E.map T.range.mkQ) from
        ⟨fun z hz => ⟨_,fit z hz,rfl⟩,bad⟩)
      have cap := (Cut.three (T:=D) (E:=E.map T.range.mkQ) (η:=y)
        ⟨fun z hz => ⟨_,fit z hz,rfl⟩,bad⟩ full).trans (Submodule.finrank_mono inf_le_left)
      omega
    have d := D.finrank_range_add_finrank_ker
    rw [show finrank K (V K) = 4 by simp [V]] at d
    have le := (Submodule.finrank_mono sub).trans bound
    omega
  by_cases lo : 3 ≤ finrank K D.ker
  · apply ((preserved T).both (eigen D.ker (by omega) A)).mono
    intro y good E _ loss fit
    have inj := good.1 E loss
    have eq (z) (hz : z ∈ D.ker) : T (A z) = U z := by
      have mem : U z ∈ T.range := (Submodule.Quotient.mk_eq_zero _).mp hz
      obtain ⟨v,hv⟩ := mem
      rw [show A z = T.leftInverse (U z) from rfl,← hv,LinearMap.leftInverse_apply_of_inj
        (LinearMap.ker_eq_bot.mpr inj)]
    obtain ⟨r,h⟩ := good.2 (by
      intro z hz n
      exact loss.exact _ (by rw [eq _ hz];exact fit z n))
    have sub : D.ker ≤ (U - r • T).ker := by
      intro z hz
      rw [LinearMap.mem_ker,LinearMap.sub_apply,LinearMap.smul_apply,← eq _ hz,h z hz,map_smul,sub_self]
    have d := (U - r • T).finrank_range_add_finrank_ker
    rw [show finrank K (V K) = 4 by simp [V]] at d
    have b := Submodule.finrank_mono sub
    exact ⟨r,by omega⟩
  exact size.mono fun y h E small loss fit => (lo (h E small loss fit)).elim

end Gen

end
end Rect33.Low.Four
#print axioms Rect33.Low.Four.Gen.near

