module

public import Setup39
public import CommonHigh39

@[expose] public section

/-! First numerical reductions for a putative length-39 formula. -/
namespace Length39
open Matrix Module MMRank Projection44 Rank38 Square39 Moving39 Rank344 Five39 High39
noncomputable section
variable {K I : Type*} [Field K] [Fintype I]
variable {a : Square K I} {η : V K} {J : Chart K} {u : P3 K}
variable {S : Set (V K)} {f g r s : V K}
variable {R : Test K} {n : ℕ}


theorem full_nine (prep : Prepared a η) : finrank K (fullZ a η) ≤ 9 := by
  let M := Rank344.M a η
  let Z := fullZ a η
  let B := B0 a η
  have dm : finrank K M = 4 := by
    unfold M
    rw [Rank344.M,a.finrank_alphaOn,show finrank K (coordinateHyperplane η) = 3 from
      Nat.add_right_cancel (hyper_dim _ prep.hη),Fintype.card_fin]
  have sub : Z ≤ B := conductor_le_of_one_mem _ _ prep.h1
  have cap : finrank K (M*Z) ≤ 12 :=
    (Submodule.finrank_mono (mul_conductor_le M B)).trans_eq (b_dim a η prep.hη)
  change finrank K Z ≤ 9
  by_cases trivial : Z = ⊥
  · rw [trivial,finrank_bot];decide
  have low := coordinate_product_growth_of_noZeroDivisors M Z
    (Submodule.one_le_finrank_iff.mp (by omega)) trivial
    (fun m hm z hz => prep.hnz m hm z (sub hz))
  omega

structure Possible (n d : ℕ) : Prop where
  full : d ≤ n
  high : n ≤ 9
  defect : 3*n ≤ 12 + 2*d
  six : n = 6 → 5 ≤ d
  seven : n = 7 → 6 ≤ d
  eight : 8 ≤ n → d = n

namespace Data
variable [Infinite K] (A : Data a η S n)
include A

theorem possible : Possible n (finrank K (fullZ a η)) := by
  obtain ⟨f,hf⟩ := A.win.live
  have le := (Submodule.finrank_mono (to_atZ a η f)).trans_eq (A.win.dim _ hf)
  have hi := full_nine A.win.prep
  have cap := A.win.defect_number
  have eq (e : 3*n = 12 + 2*finrank K (fullZ a η)) :
      finrank K (fullZ a η) + 3 ≤ n ∧
      (finrank K (fullZ a η) ≤ 4 → finrank K (fullZ a η) + 4 ≤ n) := by
    obtain ⟨c,p,h⟩ := equality_row A.win e
    have big := full_product_lower p
    refine ⟨by omega,?_⟩
    intro low
    have stronger := Length39.if_four p A.size (by rw [full_dim_rescale a η A.win.prep.hη c];exact low)
    omega
  have n9 : n ≤ 9 := by
    by_contra! large
    have := eq (by omega)
    omega
  refine ⟨le,n9,cap,?_,?_,?_⟩
  · intro e
    by_contra! low
    have nz : finrank K (fullZ a η) ≠ 3 := by
      intro h
      have := (eq (by omega)).2 (by omega)
      omega
    exact no_intermediate A.win A.size (by constructor <;> omega)
  · intro e
    by_contra! low
    exact no_intermediate A.win A.size (by constructor <;> omega)
  · intro e
    by_contra ne
    exact no_intermediate A.win A.size (by constructor <;> omega)

end Data

theorem reduction [Infinite K] (a : Square K I) (hn : a.toCoefficients.NonzeroTerms)
    (hr : Fintype.card I = 39) :
    ∃ b : Square K I, ∃ θ T m, Data b θ T m ∧ Possible m (finrank K (fullZ b θ)) := by
  obtain ⟨c,θ,_,T,m,A⟩ := window_at a hn hr Set.univ (fun _ _ _ => by simp) Set.univ_nonempty
  exact ⟨_,θ,T,m,A,A.possible⟩

end
end Length39
#print axioms Length39.line_count
#print axioms Length39.plane_count
#print axioms Length39.Data.possible
#print axioms Length39.reduction
