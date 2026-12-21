module

public import ScaleLow344

@[expose] public section

/-! A three-linear test map from the first conductor. -/
namespace Rect33.Low
open Matrix Module MMRank Projection44 Rank344 Rank39
noncomputable section
open scoped Classical
variable {K I : Type*} [Field K] [Fintype I]

variable {a : Rect K I} {η : V K}

def asWord (a : Rect K I) : (Three K →ₗ[K] V K) →ₗ[K] I → K :=
  a.toCoefficients.gamma.comp rowLinearEquiv.symm.toLinearMap

theorem asWord_injective (a : Rect K I) : Function.Injective (asWord a) :=
  a.gamma_injective.comp rowLinearEquiv.symm.injective

theorem asWord_Yrect (d : D a η) (u : Three K) :
    asWord a (Yrect a η d u) = rectWord a η u * d.val := by
  change a.toCoefficients.gamma (rowLinearEquiv.symm (rowLinearEquiv
    (a.conductorMatrix (coordinateHyperplane η) d (hyperplaneInput η u)))) = _
  rw [LinearEquiv.symm_apply_apply,ExactAlgorithm.gamma_conductorMatrix]
  rfl

def tests (a : Rect K I) (η : V K) (u : Three K) :
    D a η →ₗ[K] Three K →ₗ[K] V K where
  toFun d := Yrect a η d u
  map_add' := by
    intro x y
    apply asWord_injective a
    rw [map_add,asWord_Yrect,asWord_Yrect,asWord_Yrect,Submodule.coe_add,mul_add]
  map_smul' := by
    intro c x
    apply asWord_injective a
    rw [asWord_Yrect,RingHom.id_apply,map_smul,asWord_Yrect,Submodule.coe_smul,mul_smul_comm]

theorem tests_injective (w : Window a η) (u : Three K) (un : u ≠ 0) :
    Function.Injective (tests a η u) := by
  apply LinearMap.ker_eq_bot.mp
  apply LinearMap.ker_eq_bot'.mpr
  intro d hz
  have e : rectWord a η u * d.val = 0 := by
    rw [← asWord_Yrect,show Yrect a η d u = 0 from hz,map_zero]
  have mem : rectWord a η u ∈ M a η := by
    rw [← rectWord_range a η w.n.nonzero]
    exact ⟨u,rfl⟩
  apply Subtype.ext
  exact (w.nz _ mem _ d.property e).resolve_left fun h =>
    un (rectWord_inj a η w.n.nonzero (h.trans (map_zero _).symm))

abbrev evalH (a : Rect K I) (η : V K) : Three K →ₗ[K] (Rank344.H a η) →ₗ[K] V K :=
  (Rank344.H a η).subtype.flip

theorem eval_two (w : Window a η) (hd : 2 ≤ finrank K (D a η))
    (free : ∀ L : Submodule K (V K), finrank K L = 1 → ¬ ∀ u, L ≤ blocked (B a η) u)
    (u : Three K) (un : u ≠ 0) : 2 ≤ finrank K (evalH a η u).range := by
  let L := (evalH a η u).range
  have sub (d) : (tests a η u d).range ≤ L := by
    rintro _ ⟨v,rfl⟩
    refine ⟨⟨_,Yrect_mem a η w.n.nonzero d v⟩,?_⟩
    exact Yrect_sym a η w.n.nonzero d v u
  by_contra! lo
  have pos : L ≠ ⊥ := by
    intro h
    have z : tests a η u = 0 := by
      apply LinearMap.ext
      intro d
      exact LinearMap.range_eq_bot.mp (le_bot_iff.mp ((sub d).trans h.le))
    have hi := tests_injective w u un
    obtain ⟨d,dd,dn⟩ := (D a η).ne_bot_iff.mp (Submodule.one_le_finrank_iff.mp (by omega))
    exact dn (congrArg Subtype.val (hi (show tests a η u ⟨d,dd⟩ = tests a η u 0 by rw [z];rfl)))
  have one := Submodule.one_le_finrank_iff.mpr pos
  have dl : finrank K L = 1 := le_antisymm (Nat.le_of_lt_succ lo) one
  obtain ⟨v,hv⟩ := not_forall.mp (free L dl)
  let T := (LinearMap.applyₗ v).comp (tests a η u)
  have inj : Function.Injective T := by
    apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    intro d h
    by_contra dn
    have nz : tests a η u d ≠ 0 := fun hh => dn
      (tests_injective w u un (hh.trans (map_zero _).symm))
    have low := Submodule.one_le_finrank_iff.mpr
      (show (tests a η u d).range ≠ ⊥ from fun e => nz (LinearMap.range_eq_bot.mp e))
    have eq := Submodule.eq_of_le_of_finrank_le (sub d) (dl.le.trans low)
    exact hv (eq.ge.trans (range_blocked
      (H_sym a η w.n.nonzero (Yrect_mem a η w.n.nonzero d u)) h))
  have into : T.range ≤ L := by
    rintro _ ⟨d,rfl⟩
    exact sub d ⟨v,rfl⟩
  have high := Submodule.finrank_mono into
  rw [dl,LinearMap.finrank_range_of_inj inj] at high
  omega

end
end Rect33.Low
#print axioms Rect33.Low.eval_two
