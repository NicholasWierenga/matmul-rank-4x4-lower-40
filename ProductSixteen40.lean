module

public import DualGrowth40

@[expose] public section

/-! The two-conductor inequality also excludes a projected base product
of dimension 15 at a projected second conductor of dimension six. -/
namespace Length39.DualGrowth
open Matrix Module MMRank Projection44 Rank38 Square39 Moving39 Rank344 Five39 High39
open High39.Growth
noncomputable section
variable {K I : Type*} [Field K] [Fintype I]
variable {a : Square K I} {η f : V K} {J : Chart K} {R : Test K}

theorem base_not_invariant (rd : Ready a η J R f) (hr : Fintype.card I = 39)
    (stable : M3 a η J * (M3 a η J * B0 a η) ≤ (M3 a η J * B0 a η)) : False := by
  have prep := preparation rd
  have ex : ∃ i, 2 ≤ (a.U i).rank := by
    by_contra! no
    have cap := rank_one_cost a.rotate.rotate (fun i => Nat.le_of_lt_succ (no i))
    omega
  obtain ⟨i,hi⟩ := ex
  let C := (LinearMap.proj i : (I → K) →ₗ[K] K).ker
  have eq := le_antisymm stable (le_mul_of_one_mem _ _ rd.core.h1)
  have vanish : (M3 a η J * B0 a η) ≤ C := by
    apply invariant_le_of_pointWords _ _ C rd.core.h1 eq
    intro y hy py
    by_contra yn
    have sil : gammaOut a y = 0 := LinearMap.mem_ker.mp
      (High39.Growth.silent_product prep ((show M3 a η J * B0 a η ≤ allProducts a η from
        Submodule.mul_le.mpr fun _ hm _ hz => Submodule.mul_mem_mul (M_sub _ _ _ hm) hz) hy))
    apply Length39.no_redundancy (a:=a) hr y sil i yn
    intro j hj
    exact wide_constant prep i hi j (same_full rd i j fun m hm =>
      (isPointWord_iff_constant_on_support _ y).mp py |>.2 m hm i j yn hj)
  obtain ⟨z,hz,zn⟩ := all_active prep i
  exact zn (vanish (le_mul_of_one_mem _ _ rd.core.h1 hz))

theorem product_sixteen (rd : Ready a η J R f) (hr : Fintype.card I = 39)
    (hz : finrank K (Z3 a η J) ≤ 6) :
    16 ≤ finrank K (M3 a η J * B0 a η) := by
  let M := M3 a η J
  let B := B0 a η
  let E := M * B
  let N := coordinateOrthogonal E
  have hm : finrank K M = 3 := by
    rw [show M = (word a η J).range from rfl,LinearMap.finrank_range_of_inj
      (word_injective a η J rd.core.hη (rows_inj _ _ rd.core.hR))]
    simp [P3]
  have inc : B ≤ coordinateOrthogonal (M * N) := by
    apply (le_coordinateOrthogonal_mul_iff _ _ _).mpr
    unfold N
    rw [coordinateOrthogonal_involutive]
  have sharp := two_conductor_dimension_sum_bound M N B rd.core.h1 hm inc
  have hb : finrank K B = 12 := b_dim _ _ rd.core.hη
  have hn : finrank K N = 39 - finrank K E := by
    unfold N;rw [finrank_coordinateOrthogonal,hr]
  rw [hb,hr] at sharp
  change finrank K (conductor B M) ≤ 6 at hz
  change 16 ≤ finrank K E
  by_contra! bad
  have eq : N ≤ conductor N M := (Submodule.eq_of_le_of_finrank_le
    (conductor_le_of_one_mem N M rd.core.h1) (by omega)).ge
  have stable : M * N ≤ coordinateOrthogonal E :=
    (mul_le_iff_le_conductor _ _ _).mpr eq
  apply base_not_invariant rd hr
  have ss : E ≤ coordinateOrthogonal (M * N) := by
    intro x hx y hy
    change y ⬝ᵥ x = 0
    rw [dotProduct_comm]
    exact stable hy x hx
  have sub := (le_coordinateOrthogonal_mul_iff M E N).mp ss
  unfold N at sub
  rw [coordinateOrthogonal_involutive] at sub
  exact sub

end
end Length39.DualGrowth
#print axioms Length39.DualGrowth.product_sixteen
