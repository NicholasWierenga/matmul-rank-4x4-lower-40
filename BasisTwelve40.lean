module

public import Boundary40

@[expose] public section

/-!
# The twelve-label basis

A nonzero test supported on independent first coefficients has rank at
least three by the line and plane budgets. On a twelve-element basis
the supported test is therefore nonzero at every coordinate.
-/
namespace Length39.Three
open Matrix Module MMRank Projection44 Rank38 Square39 Moving39 Rank344 Five39 High39
open High39.Last Length39.Small
noncomputable section
variable {K I : Type*} [Field K] [Fintype I] [Infinite K]
variable {a : Square K I} {B : Set I} {H : Submodule K (V K)}
variable {i j : I} {C D : M4 K}


theorem supported_three (rect : RectBound K 3 33)
    (hn : a.toCoefficients.NonzeroTerms) (hr : Fintype.card I = 39)
    (ind : LinearIndepOn K a.U B) (hc : C ∈ a.toCoefficients.supportedTests B) (cn : C ≠ 0) :
    3 ≤ finrank K C.vecMulLinear.range := by
  let T := {i | a.toCoefficients.gamma C i ≠ 0}
  have ht : C ∈ a.toCoefficients.supportedTests T :=
    (Coefficients.mem_supportedTests _ _ _).mpr (fun _ h => not_not.mp h)
  have mass := Square39.test_mass a T C ht
  have rows : ∀ i ∈ T, a.V i ∈ matricesInto (S:=Fin 4) C.vecMulLinear.range :=
    Square39.active_rows a B ind C hc
  have pos : 0 < finrank K C.vecMulLinear.range := by
    by_contra! h
    have zero := LinearMap.range_eq_bot.mp (Submodule.finrank_eq_zero.mp (Nat.eq_zero_of_le_zero h))
    exact cn (rowLinearEquiv.injective (by rw [rowLinearEquiv_apply,map_zero];exact zero))
  by_cases line : finrank K C.vecMulLinear.range = 1
  · have := Length39.row_two a rect hn hr.le T _ line rows
    omega
  by_cases plane : finrank K C.vecMulLinear.range = 2
  · have := Length39.row_plane a hn hr.le T _ plane rows
    omega
  omega

structure Twelve (a : Square K I) (H : Submodule K (V K)) (B : Set I) : Prop where
  rect : RectBound K 3 33
  hn : a.toCoefficients.NonzeroTerms
  hr : Fintype.card I = 39
  dim : finrank K H = 3
  cols : ∀ i ∈ B, (a.U i).transpose ∈ matricesInto (S:=Fin 4) H
  card : B.ncard = 12
  ind : LinearIndepOn K a.U B

namespace Twelve
variable (A : Twelve a H B)
include A

omit [Infinite K] in
theorem test_exists : ∃ C ∈ a.toCoefficients.supportedTests B, C ≠ 0 := by
  have h := a.supportedTests_exterior_budget H B A.cols (by rw [A.dim];decide)
  rw [Fintype.card_fin,A.card,A.hr,A.dim] at h
  exact (a.toCoefficients.supportedTests B).ne_bot_iff.mp
    (Submodule.one_le_finrank_iff.mp (by omega))

theorem live (hc : C ∈ a.toCoefficients.supportedTests B) (cn : C ≠ 0) (hi : i ∈ B) :
    a.toCoefficients.gamma C i ≠ 0 := by
  let T := {i | a.toCoefficients.gamma C i ≠ 0}
  have ht : C ∈ a.toCoefficients.supportedTests T :=
    (Coefficients.mem_supportedTests _ _ _).mpr (fun _ h => not_not.mp h)
  have mass := Square39.test_mass a T C ht
  have r := supported_three A.rect A.hn A.hr A.ind hc cn
  have sub : T ⊆ B := fun i hi => by_contra fun out => hi
    ((Coefficients.mem_supportedTests _ _ _).mp hc i out)
  have eq := Set.eq_of_subset_of_ncard_le sub (by rw [A.card];omega)
  exact eq.ge hi

theorem test_rank (hc : C ∈ a.toCoefficients.supportedTests B) (cn : C ≠ 0) :
    finrank K C.vecMulLinear.range = 3 := by
  have mass := Square39.test_mass a B C hc
  have r := supported_three A.rect A.hn A.hr A.ind hc cn
  rw [A.card] at mass
  omega

theorem twelve_V : 12 ≤ finrank K (Submodule.span K (a.V '' B)) := by
  obtain ⟨C,hc,cn⟩ := A.test_exists
  have sub : C.vecMulLinear.range ≤ a.toCoefficients.supportedTestImage B :=
    le_iSup (fun D : a.toCoefficients.supportedTests B => D.val.vecMulLinear.range) ⟨C,hc⟩
  have lo := Submodule.finrank_mono sub
  rw [A.test_rank hc cn] at lo
  have high := a.supportedTestImage_mass B
  rw [Fintype.card_fin] at high
  omega

theorem one_test : finrank K (a.toCoefficients.supportedTests B) ≤ 1 := by
  obtain ⟨i,hi⟩ := Set.nonempty_of_ncard_ne_zero (by rw [A.card];decide)
  let f := ((LinearMap.proj i).comp a.toCoefficients.gamma).domRestrict
    (a.toCoefficients.supportedTests B)
  have inj : Function.Injective f := by
    apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    intro x hx
    by_contra h
    exact A.live x.property (fun e => h (Subtype.ext e)) hi hx
  exact (LinearMap.finrank_le_finrank_of_injective inj).trans_eq (finrank_self K)

omit [Infinite K] in
theorem isolate (hi : i ∈ B) :
    ∃ X : M4 K, a.toCoefficients.alpha X i ≠ 0 ∧
      ∀ U ∈ Submodule.span K (a.U '' (B \ {i})), trace (U*X) = 0 := by
  have ind : LinearIndepOn K a.U (insert i (B \ {i})) := by
    rw [Set.insert_sdiff_self_of_mem hi]
    exact A.ind
  have out := ((linearIndepOn_insert (by simp : i ∉ B \ {i})).mp ind).2
  obtain ⟨φ,pn,h⟩ := Submodule.exists_dual_map_eq_bot_of_notMem out inferInstance
  obtain ⟨X,e,_⟩ := exists_unique_trace_representation φ
  refine ⟨X,?_,?_⟩
  · change trace (a.U i * X) ≠ 0
    rwa [← e]
  intro U hu
  rw [← e]
  exact h.le (Submodule.mem_map_of_mem hu)

theorem inactive (hc : C ∈ a.toCoefficients.supportedTests (insert j B))
    (cn : C ≠ 0) (lo : finrank K C.vecMulLinear.range ≤ 2)
    (off : a.toCoefficients.gamma C i = 0) :
    a.U j ∈ Submodule.span K (a.U '' (B \ {i})) := by
  by_contra bad
  have ind := (A.ind.mono (Set.sdiff_subset (t:={i}))).insert bad
  have sub : C ∈ a.toCoefficients.supportedTests (insert j (B \ {i})) := by
    apply (Coefficients.mem_supportedTests _ _ _).mpr
    intro k hk
    by_cases h : k = i
    · rwa [h]
    exact (Coefficients.mem_supportedTests _ _ _).mp hc k (by
      rintro (rfl|hm)
      · exact hk (Set.mem_insert _ _)
      exact hk (Set.mem_insert_of_mem _ ⟨hm,h⟩))
  have cap := supported_three A.rect A.hn A.hr ind sub cn
  omega

end Twelve

omit [Infinite K] in
theorem product_single (hc : C ∈ a.toCoefficients.supportedTests B)
    (i : I) (X : M4 K)
    (off : ∀ U ∈ Submodule.span K (a.U '' (B \ {i})), trace (U*X) = 0) :
    X*C = (a.toCoefficients.gamma C i * a.toCoefficients.alpha X i) • a.V i := by
  rw [a.rotate.rotate.exact_formula]
  change ∑ k, (a.toCoefficients.gamma C k * a.toCoefficients.alpha X k) • a.V k = _
  refine Fintype.sum_eq_single i ?_
  intro k kn
  by_cases kb : k ∈ B
  · have zero : a.toCoefficients.alpha X k = 0 :=
      off _ (Submodule.subset_span ⟨k,⟨kb,kn⟩,rfl⟩)
    rw [zero,mul_zero,zero_smul]
  rw [(Coefficients.mem_supportedTests _ _ _).mp hc k kb,zero_mul,zero_smul]

omit [Infinite K] in
theorem product_two (hc : C ∈ a.toCoefficients.supportedTests (insert j B))
    (hi : i ∈ B) (out : j ∉ B) (X : M4 K)
    (off : ∀ U ∈ Submodule.span K (a.U '' (B \ {i})), trace (U*X) = 0) :
    X*C = (a.toCoefficients.gamma C i * a.toCoefficients.alpha X i) • a.V i +
      (a.toCoefficients.gamma C j * a.toCoefficients.alpha X j) • a.V j := by
  classical
  rw [a.rotate.rotate.exact_formula]
  change ∑ k, (a.toCoefficients.gamma C k * a.toCoefficients.alpha X k) • a.V k = _
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
  congr 1
  apply Finset.sum_eq_single_of_mem j (Finset.mem_erase.mpr
    ⟨fun e => out (e ▸ hi),Finset.mem_univ _⟩)
  intro k hk kj
  have kn := (Finset.mem_erase.mp hk).1
  by_cases kb : k ∈ B
  · have zero : a.toCoefficients.alpha X k = 0 :=
      off _ (Submodule.subset_span ⟨k,⟨kb,kn⟩,rfl⟩)
    rw [zero,mul_zero,zero_smul]
  have notin : k ∉ insert j B := fun h => (Set.mem_insert_iff.mp h).elim kj kb
  rw [(Coefficients.mem_supportedTests _ _ _).mp hc k notin,zero_mul,zero_smul]

end
end Length39.Three
#print axioms Length39.Three.Twelve.inactive
