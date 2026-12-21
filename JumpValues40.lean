module

public import ExtraSix40
public import QuietTwo40

@[expose] public section

/-! A fully invariant lift would also contain every second
word. Its output would then be sixteen-dimensional. -/
namespace Length39.FiveJump
open Matrix Module MMRank Projection44 Rank38 Square39 Moving39 Rank344 Five39 High39
open High39.Last High39.Growth High39.Last.Setting
noncomputable section
variable {K I : Type*} [Field K] [Fintype I]
variable {a : Square K I} {η : V K} {S : Set (V K)} {v f r : V K}
variable {L E : Submodule K (I → K)}
open scoped Classical


theorem class_small [Infinite K] (rect : RectBound K 3 33) (p : Prepared a η)
    (hr : Fintype.card I = 39) (G : Set I) (same : High39.Last.Class a η G)
    (i : I) (hi : i ∈ G) : G.ncard ≤ 3 := by
  rcases Four.split same rect p hr i hi with all|few
  · exact proportional_three a rect p.hn hr G (a.U i)
      (fun j hj => ⟨1,by rw [all _ hj,one_smul]⟩)
  exact few.trans (by decide)

theorem all_beta [Infinite K] (rect : RectBound K 3 33) (p : Prepared a η)
    (hr : Fintype.card I = 39) (tr : Triples a η) (base : B0 a η ≤ L)
    (stable : Rank344.M a η * L = L) (B : M4 K) : a.toCoefficients.beta B ∈ L := by
  let M := Rank344.M a η
  have off : conductor L M = L := by
    apply le_antisymm (conductor_le_of_one_mem _ _ p.h1)
    exact fun x hx => mem_conductor.mpr (fun m hm => stable.le (Submodule.mul_mem_mul hm hx))
  have cost (i : I) : High39.Last.Class a η (coordinateComponent L i) := by
    have h := saturated_component_restriction_finrank_le M L p.h1 i
    have same : M*L = L := stable
    rw [off,same,Nat.sub_self] at h
    exact class_of_rank p.h1 h
  let y := a.toCoefficients.beta B
  let C := Set.range (coordinateComponent L)
  let _ : Fintype C := Fintype.ofFinite C
  have sum : (∑ c : C, coordinateProjection K c.val y) = y :=
    sum_coordinateProjection_eq (fun c : C => c.val) (coordinateBlocks_pairwise_disjoint L)
      (fun i => ⟨⟨_,i,rfl⟩,mem_coordinateComponent_self L i⟩) y
  change y ∈ L
  rw [← sum]
  apply Submodule.sum_mem
  rintro ⟨_,i,rfl⟩ _
  let G := coordinateComponent L i
  have cap : G.ncard ≤ 3 := class_small rect p hr G (cost i) i (mem_coordinateComponent_self L i)
  obtain ⟨x,hx,e⟩ := project_beta tr base G (Or.inr cap) B
  exact e ▸ coordinateComponent_stable L i x hx

theorem no_invariant [Infinite K] (rect : RectBound K 3 33) (p : Prepared a η)
    (hr : Fintype.card I = 39) (tr : Triples a η) (base : B0 a η ≤ L)
    (stable : Rank344.M a η * L = L) (low : finrank K L ≤ 18) : False := by
  have full : L.map (gammaOut a) = ⊤ := by
    apply top_unique
    intro C _
    have hit (x u : V K) : vecMulVec x u ∈ L.map (gammaOut a) := by
      obtain ⟨g,hg⟩ := exists_dotProduct_eq_one _ p.hη
      let B := vecMulVec x g
      have b := all_beta rect p hr tr base stable B
      refine ⟨_,stable.le (Submodule.mul_mem_mul (words_mem _ _ u) b),?_⟩
      change gammaOut a (a.toCoefficients.alpha (vecMulVec η u) * a.toCoefficients.beta B) = _
      rw [gammaOut_mul,mul_vecMulVec,show B = vecMulVec x g from rfl,
        vecMulVec_mulVec,hg,op_smul_eq_smul,one_smul]
    have sum : C = ∑ i, vecMulVec (fun j => C j i) (Pi.single i 1) := by
      ext i j
      simp [Matrix.sum_apply,vecMulVec,Pi.single_apply]
    rw [sum]
    exact Submodule.sum_mem _ (fun _ _ => hit _ _)
  have sub : B0 a η ≤ L ⊓ (gammaOut a).ker := by
    intro x hx
    obtain ⟨u,hu⟩ := unit_row p
    have h : gammaOut a (words a η u*x) = 0 := quiet_iff.mp (base_quiet p hx) u
    rw [hu,one_mul] at h
    exact ⟨base hx,h⟩
  have d := (count_kernel (gammaOut a) L).le.trans low
  rw [full,finrank_top,show finrank K (M4 K) = 16 by simp [M4,Module.finrank_matrix]] at d
  have hi := Submodule.finrank_mono sub
  rw [b_dim _ _ p.hη] at hi
  omega

structure Case (a : Square K I) (η : V K) (S : Set (V K)) (v : V K)
    : Prop extends Jump a η S 5 v where
  hr : Fintype.card I = 39
  tr : Triples a η
  rect : RectBound K 3 33

namespace Case
variable [Infinite K] (A : Case a η S v)
include A

omit [Infinite K] in
theorem core_four : finrank K (fullZ a η) = 4 := Nat.add_right_cancel A.core

omit [Infinite K] in
theorem shift_size :
    finrank K (generated (K:=K) (X:=Model (globalDefect a η)) (Y:=QuotB a η) (shifted (globalDefect a η)) S) + 4 =
      finrank K (pool a η S) + 5 := by
  have h := size_shift (globalDefect a η) S A.window.live
  rw [global_ker A.window.prep.hη,A.core_four] at h
  exact h

theorem six_values : finrank K (defects a η S v) ≤ 6 := by
  by_contra! big
  let Q := globalDefect a η
  let B := A.band.model
  have d : finrank K (generated (K:=K) (X:=Model Q) (Y:=QuotB a η) (shifted Q) S) + 4 = finrank K (pool a η S) + 5 := A.shift_size
  have c := A.pool_cap
  have r := ExtraBand.six B A.window.line A.window.live
    (by rw [span_shift];change finrank K (generated (K:=K) (X:=Model Q) (Y:=QuotB a η) (shifted Q) S) ≤ 13 + finrank K (defects a η S v);omega)
    (by rw [span_shift];exact (by decide : 5 ≤ (7:ℕ)).trans big)
  rw [span_shift] at r
  exact big.not_ge r

theorem four_values : finrank K (defects a η S v) ≤ 4 := by
  have h : pool a η S ≠ lifted a η S v := by
    intro eq
    have stable : Rank344.M a η * lifted a η S v = lifted a η S v :=
      le_antisymm (by simpa only [eq] using A.prod_le) (le_mul_of_one_mem _ _ A.window.prep.h1)
    exact no_invariant A.rect A.window.prep A.hr A.tr base_in stable
      (A.upper.trans (Nat.add_le_add_left A.six_values 12))
  have lt := Submodule.finrank_lt_finrank_of_lt (lt_of_le_of_ne A.pool_le h)
  have c := A.upper
  have d := A.shift_size
  unfold defects
  rw [← span_shift]
  apply A.band.model.four_values A.window.line A.window.live
  rw [span_shift]
  change finrank K (generated (K:=K) (X:=Model (globalDefect a η)) (Y:=QuotB a η) (shifted (globalDefect a η)) S) ≤ 12 + finrank K (defects a η S v)
  omega

theorem sixteen : finrank K (lifted a η S v) ≤ 16 :=
  A.upper.trans (Nat.add_le_add_left A.four_values 12)

theorem near (large : 3 ≤ finrank K (defects a η S v)) :
    finrank K (lifted a η S v) ≤ finrank K (inner a η S v) + 2 := by
  have sub : pool a η S ≤ inner a η S v := fun _ hx => mem_conductor.mpr
    (fun _ hm => A.prod_le (Submodule.mul_mem_mul hm hx))
  have low := (A.toJump.lower 3 (by decide) le_rfl large).trans (Submodule.finrank_mono sub)
  have hi := A.upper
  omega

theorem speaks (large : 3 ≤ finrank K (defects a η S v)) : ¬lifted a η S v ≤ quiet a η :=
  fun silent => Four.no_quiet_two A.rect A.window.prep A.hr base_in silent A.tr
    (A.sixteen.trans (by decide)) (A.near large)

end Case
end
end Length39.FiveJump
#print axioms Length39.FiveJump.Case.four_values
#print axioms Length39.FiveJump.Case.speaks
