module

public import RowTwo344
public import TwoSlots344

@[expose] public section

/-! A first-conductor block with one row is impossible. Weighted
first coefficients have a two-dimensional kernel. Its support is
covered by two coordinate classes, leaving only six dimensions. -/
namespace Rect33.Low
open Matrix Module MMRank Projection44 Rank344 Rank39
noncomputable section
open scoped Classical
variable {K I : Type*} [Field K] [Fintype I]

variable {a : Rect K I} {G : Set I}
abbrev sectionRow (a : Rect K I) (G : Set I) :=
  includeRow (a.toCoefficients.supportedTestImage G)

theorem weighted_kill (d : finrank K (a.toCoefficients.supportedTestImage G) = 1)
    (C : Left (K:=K)) (hC : C ∈ a.toCoefficients.supportedTests G) :
    (projectBeta a G (sectionRow a G)).range ≤ (weightedU a G C).ker := by
  rintro _ ⟨B,rfl⟩
  have mem : C.vecMulLinear.range ≤ a.toCoefficients.supportedTestImage G :=
    le_iSup (fun D : a.toCoefficients.supportedTests G => D.val.vecMulLinear.range) ⟨C,hC⟩
  have zero : C * sectionRow a G = 0 := chart_test _ d _ mem
  apply LinearMap.mem_ker.mpr
  change (weightedU a G C).comp (restrictedBeta a G) (sectionRow a G * B) = 0
  rw [weighted_prod a G _ hC,mulLeftLinearMap_apply,← Matrix.mul_assoc,zero,Matrix.zero_mul]

theorem weighted_change {A C : Left (K:=K)} (live : support a A = G)
    (x : G → K) :
    weightedU a G A
      ((fun i : G => a.toCoefficients.gamma C i.val / a.toCoefficients.gamma A i.val) * x)
        = weightedU a G C x := by
  rw [weightedU,weightedU,Fintype.linearCombination_apply,Fintype.linearCombination_apply]
  apply Finset.sum_congr rfl
  intro i _
  have ne : a.toCoefficients.gamma A i.val ≠ 0 :=
    (show i.val ∈ support a A by rw [live];exact i.property)
  rw [Pi.mul_apply,smul_smul,smul_smul,mul_comm _ (x i),mul_assoc,div_mul_cancel₀ _ ne]

variable (hr : Fintype.card I = 32) (B : Block a G)
include hr B

theorem full_kernel (d : finrank K (a.toCoefficients.supportedTestImage G) = 1)
    (C : Left (K:=K)) (hc : C ∈ a.toCoefficients.supportedTests G)
    (live : support a C = G) :
    (projectBeta a G (sectionRow a G)).range = (weightedU a G C).ker ∧
      finrank K (projectBeta a G (sectionRow a G)).range = 2 := by
  let R := a.toCoefficients.supportedTestImage G
  let W := weightedU a G C
  let Y := (projectBeta a G (sectionRow a G)).range
  have ten := B.ten
  have wk : 8 ≤ finrank K W.range := by
    have sub := active_le a G C hc
    rw [live] at sub
    exact B.eight.trans (Submodule.finrank_mono sub)
  have cap : finrank K W.ker ≤ 2 := by
    have e := W.finrank_range_add_finrank_ker
    rw [Module.finrank_fintype_fun_eq_card,Set.fintypeCard_eq_ncard] at e
    omega
  have sub : Y ≤ W.ker := weighted_kill d C hc
  have gt : 2 ≤ finrank K Y := by
    by_contra! small
    have m := (Nat.add_le_add_right wk (finrank K Y)).trans
      (Nat.add_le_add_left (Submodule.finrank_mono sub) _)
    rw [W.finrank_range_add_finrank_ker,Module.finrank_fintype_fun_eq_card,
      Set.fintypeCard_eq_ncard] at m
    exact restoration a G (sectionRow a G) (projectRow R) hr (chart_id R d).1
      (Nat.le_of_lt_succ small) m
  exact ⟨Submodule.eq_of_le_of_finrank_le sub (cap.trans gt),
    le_antisymm ((Submodule.finrank_mono sub).trans cap) gt⟩

theorem no_block [IsAlgClosed K] {η : V K} (n : Normal a η) : False := by
  have d := one_row B hr n
  obtain ⟨A,hA,live⟩ := B.live
  obtain ⟨eq,dim⟩ := full_kernel hr B d A hA live
  choose C hC cn off using kill_coordinate B
  let Y := (projectBeta a G (sectionRow a G)).range
  let t := fun (i k : G) => a.toCoefficients.gamma (C i) k.val / a.toCoefficients.gamma A k.val
  have stable (i : G) (x : G → K) (hx : x ∈ Y) : t i * x ∈ Y := by
    apply eq.ge
    rw [LinearMap.mem_ker]
    exact (weighted_change (C:=C i) live x).trans (weighted_kill d _ (hC i) hx)
  obtain ⟨i,j,cover⟩ := two_zero_sets Y dim t stable
    (fun k => by unfold t;rw [off,zero_div])
  let L := fun i => G \ support a (C i)
  let N := G \ (L i ∪ L j)
  have nz (k : I) (hk : k ∈ N) (x : Left (K:=K)) :
      a.toCoefficients.beta (sectionRow a G * x) k = 0 := by
    have on (v : G) (out : k ∉ L v) : t v ⟨k,hk.1⟩ ≠ 0 := by
      have nzA : a.toCoefficients.gamma A k ≠ 0 :=
        (show k ∈ support a A by rw [live];exact hk.1)
      exact div_ne_zero (by_contra fun h => out ⟨hk.1,h⟩) nzA
    exact cover ⟨k,hk.1⟩ (on i (fun h => hk.2 (Or.inl h))) (on j (fun h => hk.2 (Or.inr h)))
      _ ⟨x,rfl⟩
  have sz := second_row_line a hr _ N (fun k hk => inactive_rows _ d k (nz k hk)) d
  have small := span_small (a:=a) N sz
  have lc (k) : finrank K (Submodule.span K (a.U '' L k)) ≤ 2 := B.off _ (hC k) (cn k)
  have total : G ⊆ L i ∪ L j ∪ N := by
    intro k hk
    by_cases h : k ∈ L i ∪ L j
    · exact Or.inl h
    exact Or.inr ⟨hk,h⟩
  have low := B.eight.trans (Submodule.finrank_mono
    (Submodule.span_mono (Set.image_mono (f:=a.U) total)))
  have a1 := union_span (a:=a) (L i) (L j)
  have a2 := union_span (a:=a) (L i ∪ L j) N
  have u := lc i
  have v := lc j
  omega

end
end Rect33.Low

#print axioms Rect33.Low.no_block

