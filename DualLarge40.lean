module

public import DualGrowth40

@[expose] public section

/-! Transfer the projected kernel inequality to the full four directions. -/
namespace Length39.DualGrowth
open Matrix Module MMRank Projection44 Rank38 Square39 Moving39 Rank344 Five39 High39
open High39.Growth
noncomputable section
variable {K I : Type*} [Field K] [Fintype I]
variable {a : Square K I} {η f : V K} {J : Chart K} {R : Test K}

theorem dual_ker (hy : η ≠ 0) :
    (dualTest a η).ker = conductor (gammaOut a).ker (Rank344.M a η) := by
  ext y
  rw [LinearMap.mem_ker,mem_conductor]
  constructor
  · rintro e _ ⟨A,hA,rfl⟩
    obtain ⟨u,hu⟩ := hyperplaneInput_surjective η hy ⟨A,hA⟩
    have eq : vecMulVec η u = A := congrArg Subtype.val hu
    rw [← eq,LinearMap.mem_ker]
    apply rowLinearEquiv.injective
    rw [map_zero]
    exact DFunLike.congr_fun e u
  · intro h
    apply LinearMap.ext
    intro u
    change rowLinearEquiv (gammaOut a (words a η u * y)) = 0
    exact (congrArg rowLinearEquiv (LinearMap.mem_ker.mp (h _ (words_mem _ _ u)))).trans
      (map_zero _)

theorem ker_sub (hy : η ≠ 0) : (dualTest a η).ker ≤ block a η J := by
  rw [dual_ker hy]
  exact fun _ hz => mem_conductor.mpr fun _ hm => mem_conductor.mp hz _ (M_sub _ _ _ hm)

theorem commuting (hy : η ≠ 0) :
    conductor (dualTest a η).ker (M3 a η J) ≤ conductor (block a η J) (Rank344.M a η) := by
  rw [dual_ker hy]
  intro y hy'
  apply mem_conductor.mpr
  intro m hm
  apply mem_conductor.mpr
  intro p hp
  rw [mul_left_comm]
  exact mem_conductor.mp (mem_conductor.mp hy' p hp) m hm

theorem dual_twenty_six (rd : Ready a η J R f) (hr : Fintype.card I = 39)
    (zero : finrank K (D3 a η J) = 0) :
    26 ≤ finrank K (dualTest a η).range := by
  have prep := preparation rd
  have b := block_small rd hr zero
  have eq := LinearMap.finrank_range_add_finrank_ker (K:=K) (V:=I → K) (V₂:=Double K) (dualTest a η)
  rw [Module.finrank_fintype_fun_eq_card,hr] at eq
  by_contra! small
  have e : (dualTest a η).ker = block a η J :=
    Submodule.eq_of_le_of_finrank_le (ker_sub prep.hη) (by omega)
  have b' : finrank K (block a η J) = 14 := by rw [e] at eq; omega
  have sub := commuting (a:=a) (J:=J) prep.hη
  rw [e] at sub
  have h := growth rd hr
  have l := Submodule.finrank_mono sub
  have sh := short_of_near _ _ _ (block_base rd)
    (by rw [b_dim _ _ prep.hη]; omega) prep.hnz
  have dm : finrank K (Rank344.M a η) = 4 := by
    rw [Rank344.M,a.finrank_alphaOn,show finrank K (coordinateHyperplane η) = 3 from
      Nat.add_right_cancel (hyper_dim _ prep.hη),Fintype.card_fin]
  have k := small_conductor _ _ dm prep.h1 sh (by omega)
  omega

end
end Length39.DualGrowth
#print axioms Length39.DualGrowth.dual_twenty_six
