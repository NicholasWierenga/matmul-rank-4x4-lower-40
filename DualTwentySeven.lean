module

public import OneAxis39
public import OneLine39
public import EqualityRead39
public import FullFive39

@[expose] public section

/-! If five full response values coexist with seven conductor
dimensions, the full dual budget must be exhausted. -/
namespace Length39
open Matrix Module MMRank Projection44 Rank38 Square39 Moving39 Rank344 Five39 High39
noncomputable section
variable {K I : Type*} [Field K] [Fintype I]
variable {a : Square K I} {η : V K} {J : Chart K} {u : P3 K}
variable {S : Set (V K)} {f g r s : V K}
variable {R : Test K} {n : ℕ}


theorem no_three (a : Square K I) (G : Set I) (small : G.ncard ≤ 3) (r : V K)
    (mem : r ∈ groupCore a G) : r = 0 := by
  classical
  by_contra rn
  obtain ⟨s,hs⟩ := exists_dotProduct_eq_one _ rn
  let T : V K →ₗ[K] M4 K := vecMulVecBilin K K r
  have inj : Function.Injective T := by
    intro x y e
    have h : s ᵥ* vecMulVec r x = s ᵥ* vecMulVec r y := congrArg (fun A => s ᵥ* A) e
    rwa [vecMul_vecMulVec,vecMul_vecMulVec,hs,one_smul,one_smul] at h
  have sub : T.range ≤ Submodule.span K (a.U '' G) := by
    rintro _ ⟨x,rfl⟩
    exact mem x
  have h := (Submodule.finrank_mono sub).trans (finrank_span_le_card (R:=K) (a.U '' G))
  rw [LinearMap.finrank_range_of_inj inj,finrank_fintype_fun_eq_card,Fintype.card_fin,
    Set.toFinset_card,Set.fintypeCard_eq_ncard] at h
  have good := h.trans ((Set.ncard_image_le (s:=G) (f:=a.U)).trans small)
  omega


theorem no_core [IsAlgClosed K] (prep : Prepared a η) (hr : Fintype.card I = 39)
    (many : 7 ≤ finrank K (fullZ a η)) (d : finrank K (planeValues a η) = 5)
    (rn : r ≠ 0) (read : ∀ i, words a η r i = 0 → Reads a η i)
    (p : V K) (core : p ∈ groupCore a {j | words a η r j = 0}) : p = 0 := by
  by_contra pn
  let G := {j | words a η r j = 0}
  have big : ¬ G.ncard ≤ 3 := fun h => pn (no_three a G h p core)
  obtain ⟨i,hi⟩ := Set.nonempty_iff_ne_empty.mpr
    (show G ≠ ∅ from fun e => big (by rw [e,Set.ncard_empty];decide))
  obtain ⟨u,hu⟩ := unit_row prep
  have expr (j : I) (hj : words a η r j = 0) :
      (u ⬝ᵥ p) • pts a η j = p := by
    have few := outside_small prep hr many d rn read j hj
    obtain ⟨c,hc⟩ := Submodule.mem_span_singleton.mp (on_axis prep j hj few pn core)
    have one : u ⬝ᵥ pts a η j = 1 := (words_apply _ _ _ _).symm.trans (congrFun hu j)
    have e : u ⬝ᵥ p = c := by rw [← hc,dotProduct_smul,one,smul_eq_mul,mul_one]
    rw [e,hc]
  have un : u ⬝ᵥ p ≠ 0 := fun h => pn ((expr i hi).symm.trans (by rw [h,zero_smul]))
  apply big
  apply same_small prep hr many d rn read i
  intro j hj v
  have eq := smul_right_injective (M:=V K) un ((expr i hi).trans (expr j hj).symm)
  rw [words_apply,words_apply,eq]

open scoped Classical

theorem full_dual [IsAlgClosed K] (rd : Ready a η J R f) (hr : Fintype.card I = 39)
    (many : 7 ≤ finrank K (fullZ a η)) (d : finrank K (planeValues a η) = 5) :
    finrank K (dualTest a η).range = 27 := by
  apply le_antisymm (dual27 rd.core.hη hr)
  by_contra! small
  let prep := as_prepared rd
  obtain ⟨u,un,b,bn,kill⟩ := five_singular d J
  have vn : u ᵥ* J ≠ 0 := fun h => un (rows_inj _ _ rd.core.hR (h.trans J.vecMulLinear.map_zero.symm))
  obtain ⟨dim,codes⟩ := equality_control rd hr (Nat.le_of_lt_succ small) d un bn kill
    (cap_ker prep many _ vn)
  have read := fun i hi => combined_reads prep many d i (codes i hi)
  let U := evaluatedDual a η (u ᵥ* J) b
  have pos : 1 ≤ finrank K (coordinateOrthogonal U) := by
    rw [finrank_coordinateOrthogonal,Fintype.card_fin,show finrank K U = 3 from dim]
  obtain ⟨p,hp,pn⟩ := (coordinateOrthogonal U).ne_bot_iff.mp (Submodule.one_le_finrank_iff.mp pos)
  have supp := supported_at p hp
  exact pn (no_core prep hr many d vn read p
    (simple_in_core a _ p b bn ((Coefficients.mem_supportedTests _ _ _).mp supp)))

end
end Length39
#print axioms Length39.full_five
#print axioms Length39.no_core
#print axioms Length39.full_dual
