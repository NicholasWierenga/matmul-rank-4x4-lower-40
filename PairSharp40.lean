module

public import SupportedOne40
public import FourRankDrop40

@[expose] public section

/-! Two independent blocked directions cost five dimensions outside the physical readings. At a row with no supported test the cost increases to six. -/
namespace Length39.Four
open Matrix Module MMRank Projection44 Rank38 Square39 Moving39 Rank344 Five39 High39
open High39.Last High39.Growth
noncomputable section
variable {K I : Type*} [Field K] [Fintype I]
variable {a : Square K I} {η : V K} {S : Set (V K)} {f g r s v : V K}


open scoped Classical
open High39.Tests Length39.Projected Length39.Joint
variable {x y : V K} {D : Submodule K (Pair K)} {n : ℕ}

def pairMatrix (x y : V K) : Pair K →ₗ[K] M4 K :=
  ((vecMulVecBilin K K).flip x).coprod ((vecMulVecBilin K K).flip y)

omit [Fintype I] in
theorem pair_injective (xn : x ≠ 0) (out : y ∉ Submodule.span K {x}) :
    Function.Injective (pairMatrix x y) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro p h
  change vecMulVec p.1 x + vecMulVec p.2 y = 0 at h
  obtain ⟨b,by',bx⟩ := unit_separate y x out
  have second := congrArg (fun A : M4 K => A *ᵥ b) h
  simp only [add_mulVec,vecMulVec_mulVec,op_smul_eq_smul,dotProduct_comm x b,
    dotProduct_comm y b,bx,by',zero_smul,one_smul,zero_add,zero_mulVec] at second
  obtain ⟨c,cx⟩ := exists_dotProduct_eq_one _ xn
  have first := congrArg (fun A : M4 K => A *ᵥ c) h
  simp only [add_mulVec,vecMulVec_mulVec,op_smul_eq_smul,dotProduct_comm x c,cx,
    second,one_smul,smul_zero,add_zero,zero_mulVec] at first
  exact Prod.ext first second

theorem pair_tested (atom : ∀ i, (words a η r i • (x ᵥ* a.W i),
      words a η r i • (y ᵥ* a.W i)) ∈ D) (xn : x ≠ 0) (out : y ∉ Submodule.span K {x}) :
    8 ≤ finrank K D + finrank K (a.toCoefficients.supportedTests {i | words a η r i = 0}) := by
  let G := {i | words a η r i = 0}
  have sub : (test D).ker.map (pairMatrix x y) ≤ a.toCoefficients.supportedTests G := by
    rintro _ ⟨p,hp,rfl⟩
    exact (Coefficients.mem_supportedTests _ _ _).mpr (supports atom p hp)
  have d := (test D).finrank_range_add_finrank_ker
  have hi := (test D).range.finrank_le
  rw [Subspace.dual_finrank_eq] at hi
  rw [Module.finrank_prod,show finrank K (V K) = 4 by simp [V]] at d
  have low := Submodule.finrank_mono sub
  rw [← (Submodule.equivMapOfInjective _ (pair_injective xn out) _).finrank_eq] at low
  exact d.ge.trans (Nat.add_le_add hi low)

theorem pair_chart (a : Square K I) (η f : V K) (w : coordinateHyperplane f)
    (xn : x ≠ 0) (out : y ∉ Submodule.span K {x}) :
    8 ≤ finrank K ((chartSpan a η f).map (doubleAt w x y)) +
      finrank K (a.toCoefficients.supportedTests {i | words a η w.val i = 0}) := by
  apply pair_tested _ xn out
  intro i
  rw [← atom a η w.val x i,← atom a η w.val y i]
  exact ⟨_,⟨_,⟨Pi.single i 1,rfl⟩,rfl⟩,rfl⟩

section
variable {X : Type*} [AddCommGroup X] [Module K X] [FiniteDimensional K X]
variable {Y : Type*} [AddCommGroup Y] [Module K Y]
variable {U W : Submodule K X}

omit [Fintype I] in
theorem sharp (T : X →ₗ[K] Y) (sub : U ≤ W) (k l : ℕ)
    (du : k ≤ finrank K U) (dw : finrank K W ≤ 25)
    (low : finrank K (U.map T) ≤ 2) (high : l ≤ finrank K (W.map T)) (tot : k + l = 27) :
    finrank K (W.map T) = l ∧ finrank K U = k ∧ finrank K W = 25 ∧
      (W ⊓ T.ker : Submodule K X) ≤ U := by
  have le := inf_le_inf_right T.ker sub
  have r := Submodule.finrank_mono le
  have h := count_kernel T U
  have h' := count_kernel T W
  have e := Submodule.eq_of_le_of_finrank_le le (by omega)
  exact ⟨by omega,by omega,by omega,e.ge.trans inf_le_left⟩

end

abbrev testNumber (a : Square K I) (η : V K) (r : V K) :=
  finrank K (a.toCoefficients.supportedTests {i | words a η r i = 0})


omit [Fintype I] in
theorem two_members (L : Submodule K (V K)) (d : 2 ≤ finrank K L) :
    ∃ x ∈ L, ∃ y ∈ L, x ≠ 0 ∧ y ∉ Submodule.span K {x} := by
  obtain ⟨x,hx,xn⟩ := (Submodule.ne_bot_iff _).mp (Submodule.one_le_finrank_iff.mp
    (show 1 ≤ finrank K L from (by decide : 1 ≤ 2).trans d))
  have less : Submodule.span K {x} < L := by
    apply lt_of_le_not_ge ((Submodule.span_singleton_le_iff_mem _ _).mpr hx)
    intro back
    have h := (Submodule.finrank_mono back).trans_eq (finrank_span_singleton xn)
    exact (by decide : ¬ (2:ℕ) ≤ 1) (d.trans h)
  obtain ⟨y,hy,out⟩ := IsConcreteLE.exists_of_lt less
  exact ⟨_,hx,_,hy,xn,out⟩

theorem chart_atom (a : Square K I) (η f : V K) (w : coordinateHyperplane f)
    (x y : V K) (i : I) (hi : words a η w.val i = 0) :
    chartTest a η f (Pi.single i 1) ∈ chartSpan a η f ⊓ (doubleAt w x y).ker := by
  constructor
  · rw [chart_eq];exact ⟨_,rfl⟩
  apply LinearMap.mem_ker.mpr
  change (readAt w.val x (dualTest a η (Pi.single i 1)),readAt w.val y (dualTest a η (Pi.single i 1))) = 0
  rw [atom,atom,hi,zero_smul,zero_smul]
  rfl

theorem tight_labels (A : Data a η S n)
    (small : finrank K (chartSpan a η f) ≤ 25)
    (w : coordinateHyperplane f) (wn : w ≠ 0) (blocked : 2 ≤ finrank K (rowQ a η f w).ker)
    (k l : ℕ) (sum : k+l=27)
    (wide : k ≤ finrank K (chartBoth a η f)) (limited : l + testNumber a η w.val ≤ 8) :
    finrank K (chartBoth a η f) = k ∧ finrank K (chartSpan a η f) = 25 ∧
      ∀ i, words a η w.val i = 0 → chartTest a η f (Pi.single i 1) ∈ chartBoth a η f := by

  let _ : AddCommGroup (Space K (coordinateHyperplane f)) := LinearMap.addCommGroup
  obtain ⟨x,hx,y,hy,xn,out⟩ := two_members _ blocked
  have low := blocked_pair (projectedMaps a η f) (coordinateHyperplane f).subtype
    (show (coordinateHyperplane f).subtype w ≠ 0 from fun e => wn (Subtype.ext e))
    (LinearMap.mem_ker.mp hx) (LinearMap.mem_ker.mp hy)
  have sub : chartBoth a η f ≤ chartSpan a η f :=
    include_all a η (atZ a η f) (coordinateHyperplane f).subtype
      (fun _ h u => block_beta a η h u.property) A.win.prep.hη _ le_rfl
  let T := doubleAt w x y
  have high : l ≤ finrank K ((chartSpan a η f).map T) :=
    Nat.le_of_add_le_add_right (limited.trans (pair_chart a η f w xn out))
  obtain ⟨_,du,dw,cut⟩ := sharp (K:=K) (X:=Space K (coordinateHyperplane f)) (Y:=Pair K)
    T sub k l wide small low high sum

  exact ⟨du,dw,fun i hi => cut (chart_atom a η f w x y i hi)⟩

end
end Length39.Four
