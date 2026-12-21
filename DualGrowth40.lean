module

public import DataOnOpen40
public import Fifteen39

@[expose] public section

/-!
# Growth of the dual span when the first conductor vanishes

The orthogonal complement of the projected product can itself be used as
a second code. At dimension 15 this code would be invariant. At 14,
if also annihilated by the full products, it has a full conductor of
dimension at least 12. The component cost excludes both possibilities.
-/
namespace Length39.DualGrowth
open Matrix Module MMRank Projection44 Rank38 Square39 Moving39 Rank344 Five39 High39
open High39.Growth
noncomputable section
variable {K I : Type*} [Field K] [Fintype I]
variable {a : Square K I} {η f : V K} {J : Chart K} {R : Test K}

theorem preparation (rd : Ready a η J R f) : Prepared a η :=
  ⟨rd.core.hη,rd.core.hgen,rd.core.hreg,rd.nonzero,M_sub _ _ _ rd.core.h1,
    rd.core.hnz,rd.hdir⟩

theorem same_full (rd : Ready a η J R f) (i j : I)
    (same : ∀ m ∈ M3 a η J, m i = m j) :
    ∀ m ∈ Rank344.M a η, m i = m j := by
  classical
  have hp : evaluated a η {i,j} ≠ ⊤ := by
    intro ht
    have hle := finrank_span_le_card (R := K) ((pts a η) '' ({i,j} : Set I))
    rw [Set.toFinset_card,Set.fintypeCard_eq_ncard] at hle
    have cap := hle.trans ((Set.ncard_image_le (f := pts a η) (s := {i,j})).trans
      (Set.ncard_insert_le i {j}))
    change finrank K (evaluated a η {i,j}) ≤ ({j} : Set I).ncard + 1 at cap
    rw [ht,finrank_top,Module.finrank_fintype_fun_eq_card,Fintype.card_fin,Set.ncard_singleton] at cap
    contradiction
  have he : J *ᵥ pts a η i = J *ᵥ pts a η j := by
    funext k
    have hd := same (word a η J (Pi.single k 1)) ⟨_,rfl⟩
    rw [value,value,← dotProduct_mulVec,← dotProduct_mulVec,
      single_dotProduct,single_dotProduct,one_mul,one_mul] at hd
    exact hd
  let x : evaluated a η {i,j} := ⟨pts a η i,Submodule.subset_span ⟨i,by simp,rfl⟩⟩
  let y : evaluated a η {i,j} := ⟨pts a η j,Submodule.subset_span ⟨j,by simp,rfl⟩⟩
  have hxy : x = y := rd.core.hg _ hp he
  have h : pts a η i = pts a η j := congrArg Subtype.val hxy
  rintro _ ⟨A,hA,rfl⟩
  obtain ⟨u,hu⟩ := hyperplaneInput_surjective η rd.core.hη ⟨A,hA⟩
  have eq : vecMulVec η u = A := congrArg Subtype.val hu
  rw [← eq]
  change words a η u i = words a η u j
  rw [words_apply,words_apply,h]

abbrev block (a : Square K I) (η : V K) (J : Chart K) :=
  conductor (gammaOut a).ker (M3 a η J)

theorem block_orth : block a η J ≤ coordinateOrthogonal (M3 a η J * a.toCoefficients.gamma.range) := by
  apply (le_coordinateOrthogonal_mul_iff _ _ _).mpr
  rw [mul_le_iff_le_conductor]
  intro y hy
  apply mem_conductor.mpr
  intro m hm
  have z := LinearMap.mem_ker.mp (mem_conductor.mp hy m hm)
  apply Submodule.mem_orthogonalBilin.mpr
  rintro _ ⟨C,rfl⟩
  have e := congrArg (fun X => trace (X*C)) z
  change (∑ i, trace (a.W i * C) * (m * y) i) = 0
  simpa only [gammaOut,Fintype.linearCombination_apply,Matrix.sum_mul,
    Matrix.smul_mul,trace_sum,trace_smul,smul_eq_mul,Matrix.zero_mul,trace_zero,mul_comm] using e

theorem block_base (rd : Ready a η J R f) : B0 a η ≤ block a η J := by
  intro z hz
  exact mem_conductor.mpr fun m hm =>
    High39.Growth.silent_product (preparation rd)
      (Submodule.mul_mem_mul (M_sub _ _ _ hm) hz)

theorem not_invariant (rd : Ready a η J R f) (hr : Fintype.card I = 39)
    (stable : M3 a η J * block a η J ≤ block a η J) : False := by
  have prep := preparation rd
  have ex : ∃ i, 2 ≤ (a.U i).rank := by
    by_contra! no
    have cap := rank_one_cost a.rotate.rotate (fun i => Nat.le_of_lt_succ (no i))
    omega
  obtain ⟨i,hi⟩ := ex
  let C := (LinearMap.proj i : (I → K) →ₗ[K] K).ker
  have eq := le_antisymm stable (le_mul_of_one_mem _ _ rd.core.h1)
  have vanish : block a η J ≤ C := by
    apply invariant_le_of_pointWords _ _ C rd.core.h1 eq
    intro y hy py
    by_contra yn
    have sil : gammaOut a y = 0 := LinearMap.mem_ker.mp
      (conductor_le_of_one_mem _ _ rd.core.h1 hy)
    apply Length39.no_redundancy (a:=a) hr y sil i yn
    intro j hj
    exact wide_constant prep i hi j (same_full rd i j fun m hm =>
      (isPointWord_iff_constant_on_support _ y).mp py |>.2 m hm i j yn hj)
  obtain ⟨z,hz,zn⟩ := all_active prep i
  exact zn (vanish (block_base rd hz))

theorem growth (rd : Ready a η J R f) (hr : Fintype.card I = 39) :
    3 * finrank K (block a η J) ≤
      30 + finrank K (D3 a η J) + finrank K (conductor (block a η J) (M3 a η J)) := by
  have hm : finrank K (M3 a η J) = 3 := by
    rw [M3,LinearMap.finrank_range_of_inj (word_injective a η J rd.core.hη
      (rows_inj _ _ rd.core.hR))]
    simp [P3]
  have h := two_conductor_dimension_sum_bound _ _ _ rd.core.h1 hm block_orth
  rw [a.finrank_range_gamma,Fintype.card_fin,hr] at h
  have high : finrank K (block a η J) ≤ 39 := (block a η J).finrank_le.trans_eq
    (by rw [Module.finrank_fintype_fun_eq_card,hr])
  unfold D3
  omega

theorem block_small (rd : Ready a η J R f) (hr : Fintype.card I = 39)
    (zero : finrank K (D3 a η J) = 0) :
    finrank K (block a η J) ≤ 14 := by
  have h := growth rd hr
  have le := conductor_le_of_one_mem (block a η J) _ rd.core.h1
  by_contra! hi
  have back := (Submodule.eq_of_le_of_finrank_le le (by omega)).ge
  apply not_invariant rd hr
  exact (mul_le_iff_le_conductor _ _ _).mpr back

end
end Length39.DualGrowth
#print axioms Length39.DualGrowth.block_small
