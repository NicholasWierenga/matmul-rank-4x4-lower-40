module

public import NoModule39

@[expose] public section

/-! The full physical tests separate every row. -/
namespace Square39
open Matrix Module MMRank Projection44
noncomputable section
variable {K I : Type*} [Field K] [Fintype I]
variable (a : Square K I)


variable (η : V K) (J : Chart K)

theorem separate [Infinite K] (R : Test K) (f : V K) (rd : Rank38.Ready a η J R f)
    (hr : Fintype.card I = 38) (hd : Rank344.D a η ≠ ⊥)
    (x : V K) (h : ∀ C ∈ Rank344.Phys a η, x ᵥ* C = 0) : x = 0 := by
  obtain ⟨w,hw,wn⟩ := Submodule.ne_bot_iff _ |>.mp hd
  let d : Rank344.D a η := ⟨w,hw⟩
  let C := (a.conductorMatrix (coordinateHyperplane η) d).comp (hyperplaneInput η)
  have mem (y : V K) : a.toCoefficients.alpha (hyperplaneInput η y).val ∈ Rank344.M a η :=
    ⟨_,(hyperplaneInput η y).property,rfl⟩
  have read (y : V K) : a.toCoefficients.gamma (C y) =
      a.toCoefficients.alpha (hyperplaneInput η y).val * w := by
    unfold C
    rw [LinearMap.comp_apply,a.gamma_conductorMatrix]
  have test (y : V K) : C y ∈ Rank344.Phys a η := by
    change a.toCoefficients.gamma (C y) ∈ Rank344.E a η
    rw [read]
    exact Submodule.mul_mem_mul (mem y) hw
  have zero : C x = 0 := by
    ext i j
    have w : (Pi.single i 1) ᵥ* C x = 0 :=
      (a.conductorMatrix_hyperplane_reciprocity η rd.core.hη d x (Pi.single i 1)).trans
        (h _ (test _))
    simpa using congrFun w j
  have id := read x
  rw [zero,map_zero] at id
  have nz := full_nozero38 a rd.nonzero η rd.core.hη (M_sub a η J rd.core.h1)
    rd.core.hgen hr.le
  have eq := (nz _ (mem x) _ hw id.symm).resolve_right wn
  apply hyperplaneInput_injective η rd.core.hη
  rw [map_zero]
  apply Subtype.ext
  exact a.alpha_injective (eq.trans (map_zero _).symm)

omit [Fintype I] in
theorem outside_chart (hi : Function.Injective J.vecMulLinear) :
    ∃ x : V K, x ∉ J.vecMulLinear.range := by
  have dim : finrank K J.vecMulLinear.range = 3 := by
    rw [LinearMap.finrank_range_of_inj hi]
    simp
  have hn : J.vecMulLinear.range ≠ ⊤ := by
    intro he
    rw [he,finrank_top,Module.finrank_fintype_fun_eq_card,Fintype.card_fin] at dim
    contradiction
  obtain ⟨x,_,hx⟩ := IsConcreteLE.exists_of_lt (lt_top_iff_ne_top.mpr hn)
  exact ⟨x,hx⟩

end
end Square39
