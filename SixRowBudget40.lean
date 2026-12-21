module

public import SupportedOne40
public import WideChart
public import DualTwentySeven

@[expose] public section

/-! At a low full row, the vanishing labels have second rows in a
plane. Seven labels allow at most one independent supported test. -/

namespace Length39.SixRow
open Matrix Module MMRank Projection44 Rank38 Square39 Moving39 Rank344 Five39 High39
open High39.Last High39.Growth
noncomputable section
open scoped Classical
variable {K I : Type*} [Field K] [Fintype I]
variable {a : Square K I} {η : V K} {S : Set (V K)} {f r s v : V K}

abbrev ZeroSet (a : Square K I) (η r : V K) := {i | words a η r i = 0}

theorem seven [Infinite K] (A : Data a η S 6) (full : finrank K (fullZ a η) = 6)
    (hr : r ∈ lowRows a η) : (ZeroSet a η r).ncard ≤ 7 := by
  let p := A.win.prep
  have two : finrank K (response a η r).ker = 2 := by
    have up := response_two p (by omega) r hr.1
    have e := (response a η r).finrank_range_add_finrank_ker
    rw [show finrank K (V K) = 4 by simp [V]] at e
    have lo := hr.2
    omega
  apply Length39.row_plane a p.hn A.size.le _ _ two
  intro i hi
  apply (mem_matricesInto _ _).mpr
  apply missing_at p (by omega)
  intro F
  obtain ⟨z,e⟩ := full_lifts p full r hr F
  rw [← e,Pi.mul_apply,show words a η r i = 0 from hi,zero_mul]

theorem one_test (a : Square K I) (G : Set I) (hg : G.ncard ≤ 7) :
    finrank K (a.toCoefficients.supportedTests G) ≤ 1 := by
  have cap := Four.support_core a G
  have low := a.supportedTestImage_mass G
  rw [Fintype.card_fin] at low
  have width : finrank K (Submodule.span K (a.V '' G)) ≤ G.ncard :=
    a.rotate.finrank_span_coefficients_le_ncard G
  have le := Submodule.finrank_mono
    (matricesColumns_le_of_le_core (Submodule.span K (a.U '' G)) (groupCore a G) le_rfl)
  rw [LinearEquiv.finrank_map_eq,finrank_matricesInto,Fintype.card_fin] at le
  have core := a.finrank_span_coefficients_le_ncard G
  exact cap.trans (Nat.mul_le_mul (show finrank K (groupCore a G) ≤ 1 by omega)
    (show finrank K (a.toCoefficients.supportedTestImage G) ≤ 1 by omega))

theorem twenty [Infinite K] (A : Data a η S 6) (full : finrank K (fullZ a η) = 6)
    (hi : finrank K (planeValues a η) = 4) : finrank K (combined a η) = 20 := by
  obtain ⟨f,hf,h⟩ := chart_cap A.win full.ge
  have fn := (A.win.center f hf).1
  obtain ⟨v,out,hv,_⟩ := choose_axis fn fn fn
  have vn : v ≠ 0 := fun e => out (e.symm ▸ Submodule.zero_mem _)
  let _ : AddCommGroup (Double K) := LinearMap.addCommGroup
  have zero : (probes a η).range ⊓ (diagonal K).range = (⊥ : Submodule K (Double K)) := by
    apply eq_bot_iff.mpr
    rintro _ ⟨b,⟨s,rfl⟩⟩
    rw [diagonal_disjoint (by omega) v (h _ vn hv) s b,map_zero]
    exact Submodule.zero_mem _
  have eq := Submodule.finrank_sup_add_finrank_inf_eq (K:=K) (V:=Double K)
    (probes a η).range (diagonal K).range
  rw [zero,finrank_bot,probe_size,hi,LinearMap.finrank_range_of_inj diagonal_inj,
    show finrank K (V K) = 4 by simp [V],add_zero] at eq
  exact eq

end
end Length39.SixRow

#print axioms Length39.SixRow.twenty
#print axioms Length39.SixRow.seven

