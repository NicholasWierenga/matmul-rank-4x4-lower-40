module

public import FourLowRank344

@[expose] public section

namespace Rect33.Low.Four
open Matrix Module MMRank Projection44 Rank344 Rank39
noncomputable section
open scoped Classical
variable {K I : Type*} [Field K] [Fintype I]
variable {a : Rect K I} {η : V K}


namespace Gen
variable {W : Type*} [AddCommGroup W] [Module K W] [FiniteDimensional K W]

theorem remove (T U : V K →ₗ[K] W) :
    ∃ r : K, Gen (fun η => ∀ E : Submodule K W, finrank K E ≤ 4 → Cut T η E → Fits U η E →
      (U - r • T).range ≤ E) := by
  by_cases h : ∃ r : K, finrank K (U - r • T).range ≤ 1
  · obtain ⟨r,h⟩ := h
    refine ⟨r,(preserved (U - r • T)).mono ?_⟩
    intro y hy E _ loss fit
    by_contra bad
    have inj := hy E (show Cut (U - r • T) y E from
      ⟨fun z hz => E.sub_mem (fit z hz) (E.smul_mem r (loss.fits z hz)),bad⟩)
    rw [LinearMap.finrank_range_of_inj inj,show finrank K (V K) = 4 by simp [V]] at h
    omega
  exact ⟨0,(near T U).mono fun y good E small loss fit => (h (good E small loss fit)).elim⟩

omit [FiniteDimensional K W] in
theorem exclude (T : V K →ₗ[K] W) (Y : Submodule K W) :
    Gen (fun η => ∀ E, Cut T η E → Y ≤ E → Y ⊓ T.range = ⊥) := by
  by_cases bot : Y ⊓ T.range = ⊥
  · exact pure fun _ _ _ _ => bot
  obtain ⟨_,⟨hy,⟨v,rfl⟩⟩,ne⟩ := (Submodule.ne_bot_iff _).mp bot
  apply (nonzero v).mono
  intro η good E loss sub
  exact (ne (by rw [good (loss.exact v (sub hy)),map_zero])).elim

def remainder (T : V K →ₗ[K] W) (U : I → V K →ₗ[K] W) (r : I → K) :=
  ⨆ j, (U j - r j • T).range

theorem combined (T : V K →ₗ[K] W) (U : I → V K →ₗ[K] W) :
    ∃ r : I → K, Gen (fun η => ∀ E : Submodule K W, finrank K E ≤ 4 → Cut T η E →
      (∀ j, Fits (U j) η E) → 3 + finrank K (remainder T U r) ≤ finrank K E) := by
  choose r good using fun j => remove T (U j)
  let Y := remainder T U r
  refine ⟨r,((preserved T).both ((exclude T Y).both (all good))).mono ?_⟩
  intro η h E small loss fit
  have inj := h.1 E loss
  have sub : Y ≤ E := iSup_le fun j => h.2.2 j E small loss (fit j)
  have eq : Y ⊓ T.range = ⊥ := h.2.1 E loss sub
  let X := E ⊓ T.range
  have inter : Y ⊓ X = ⊥ := eq_bot_iff.mpr
    ((inf_le_inf_left _ (show X ≤ T.range from inf_le_right)).trans eq.le)
  have le := Submodule.finrank_mono (sup_le sub (show X ≤ E from inf_le_left))
  have d := Submodule.finrank_sup_add_finrank_inf_eq Y X
  rw [inter,finrank_bot] at d
  have hi : 3 ≤ finrank K X := loss.three inj
  change 3 + finrank K Y ≤ finrank K E
  omega

end Gen

end
end Rect33.Low.Four
#print axioms Rect33.Low.Four.Gen.combined

