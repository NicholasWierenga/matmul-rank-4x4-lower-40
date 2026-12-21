module

public import ConstantSix39

@[expose] public section

/-! Simultaneous evaluation on two independent middle rows
at a parameter on the chart has rank at least six. -/
namespace Length39.Joint
open Matrix Module MMRank Projection44 Rank38 Square39 Moving39 Rank344 Five39 High39
noncomputable section
variable {K I : Type*} [Field K] [Fintype I]
variable {a : Square K I} {η : V K} {J : Chart K} {u : P3 K}
variable {S : Set (V K)} {f g r s : V K}
variable {R : Test K} {n : ℕ}

open High39.Last High39.Tests Length39.Projected

abbrev Pair (K : Type*) [Field K] := V K × V K

def test (D : Submodule K (Pair K)) : Pair K →ₗ[K] Dual K D where
  toFun z := (((dotProductBilin K K z.1).coprod (dotProductBilin K K z.2))).domRestrict D
  map_add' := by
    intro x y
    apply LinearMap.ext
    intro s
    change ((x.1+y.1) ⬝ᵥ s.val.1) + ((x.2+y.2) ⬝ᵥ s.val.2) =
      (x.1 ⬝ᵥ s.val.1 + x.2 ⬝ᵥ s.val.2) + (y.1 ⬝ᵥ s.val.1 + y.2 ⬝ᵥ s.val.2)
    rw [add_dotProduct,add_dotProduct]
    abel
  map_smul' := by
    intro c x
    apply LinearMap.ext
    intro s
    change ((c • x.1) ⬝ᵥ s.val.1) + ((c • x.2) ⬝ᵥ s.val.2) =
      c • (x.1 ⬝ᵥ s.val.1 + x.2 ⬝ᵥ s.val.2)
    rw [smul_dotProduct,smul_dotProduct,smul_add]

omit [Fintype I] in
theorem square_cap (L : Submodule K (V K)) :
    finrank K (L.prod L) ≤ finrank K L + finrank K L := by
  let T := L.subtype.prodMap L.subtype
  have sub : L.prod L ≤ T.range := fun p hp => ⟨(⟨_,hp.1⟩,⟨_,hp.2⟩),rfl⟩
  exact (Submodule.finrank_mono sub).trans (T.finrank_range_le.trans_eq (by rw [Module.finrank_prod]))

variable {x y : V K} {D : Submodule K (Pair K)}

theorem supports (atom : ∀ i, (words a η r i • (x ᵥ* a.W i),
      words a η r i • (y ᵥ* a.W i)) ∈ D)
    (p : Pair K) (hp : p ∈ (test D).ker) (i : I) (hi : words a η r i ≠ 0) :
    a.toCoefficients.gamma (vecMulVec p.1 x + vecMulVec p.2 y) i = 0 := by
  have e := DFunLike.congr_fun (LinearMap.mem_ker.mp hp) ⟨_,atom i⟩
  change (p.1 ⬝ᵥ (words a η r i • (x ᵥ* a.W i))) +
    (p.2 ⬝ᵥ (words a η r i • (y ᵥ* a.W i))) = 0 at e
  rw [dotProduct_smul,dotProduct_smul,← smul_add,smul_eq_mul] at e
  change trace (a.W i * (vecMulVec p.1 x + vecMulVec p.2 y)) = 0
  rw [Matrix.mul_add,trace_add,mul_vecMulVec,mul_vecMulVec,trace_vecMulVec,trace_vecMulVec]
  have h := (mul_eq_zero.mp e).resolve_left hi
  rwa [dotProduct_comm p.1,dotProduct_comm p.2,← dotProduct_mulVec,← dotProduct_mulVec,
    dotProduct_comm x,dotProduct_comm y] at h

theorem tested (atom : ∀ i, (words a η r i • (x ᵥ* a.W i),
      words a η r i • (y ᵥ* a.W i)) ∈ D) (xn : x ≠ 0) (out : y ∉ Submodule.span K {x})
    (small : finrank K (groupCore a {i | words a η r i = 0}) ≤ 1) :
    6 ≤ finrank K D := by
  let G := {i | words a η r i = 0}
  let L := groupCore a G
  have read (p : Pair K) (hp : p ∈ (test D).ker) (z : V K) :
      (x ⬝ᵥ z) • p.1 + (y ⬝ᵥ z) • p.2 ∈ L := by
    intro b
    have e := a.mul_mem_span_of_gamma_supported G _ (supports atom p hp) (vecMulVec z b)
    rw [mul_vecMulVec,add_mulVec,vecMulVec_mulVec,vecMulVec_mulVec,op_smul_eq_smul,
      op_smul_eq_smul] at e
    exact e
  obtain ⟨s,sy,sx⟩ := unit_separate y x out
  have sub : (test D).ker ≤ L.prod L := by
    intro p hp
    have b := read p hp s
    rw [dotProduct_comm x s,dotProduct_comm y s,sx,sy,zero_smul,one_smul,zero_add] at b
    obtain ⟨t,tx⟩ := exists_dotProduct_eq_one _ xn
    have h := read p hp t
    rw [dotProduct_comm x t,tx,one_smul] at h
    exact ⟨(Submodule.add_mem_iff_left L (L.smul_mem _ b)).mp h,b⟩
  have d := (test D).finrank_range_add_finrank_ker
  have hi := (test D).range.finrank_le
  rw [Subspace.dual_finrank_eq] at hi
  rw [Module.finrank_prod,show finrank K (V K) = 4 by simp [V]] at d
  have low := (Submodule.finrank_mono sub).trans (square_cap L)
  have one : finrank K L ≤ 1 := small
  have tiny := low.trans (Nat.add_le_add one one)
  omega

end
end Length39.Joint
