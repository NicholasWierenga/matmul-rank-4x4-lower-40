module

public import Fifteen39
public import FreeSeven39

@[expose] public section

/-! Seven projected dimensions force a full decomposable word
on a chart with at most fifteen dual-kernel dimensions. -/
namespace Length39
open Matrix Module MMRank Projection44 Rank38 Square39 Moving39 Rank344 Five39 High39
noncomputable section
variable {K I : Type*} [Field K] [Fintype I]
variable {a : Square K I} {η : V K} {J : Chart K} {u : P3 K}
variable {S : Set (V K)} {f g r s : V K}
variable {R : Test K} {n : ℕ}


structure Decomposable (a : Square K I) (η : V K) where
  prep : Prepared a η
  size : Fintype.card I = 39
  generic : ∀ G, η ∈ secondCols a G → secondCols a G = ⊤
  bound : finrank K (dualTest a η).ker ≤ 15
  h : coordinateHyperplane η
  hn : h ≠ 0
  φ : Dual K (planeValues a η)
  pn : φ ≠ 0
  z : fullZ a η
  eq : fullTable a η z = onlyRow a η h φ

theorem decomposable [IsAlgClosed K] (A : Data a η S 7) :
    ∃ b : Square K I, Nonempty (Decomposable b η) := by
  have seven := Length39.Section.exact_seven A
  obtain ⟨f,hf,free⟩ := free_seven A.win A.size seven.ge
  obtain ⟨fn,c,J,R,_,rd,safe⟩ := A.win.center f hf
  let B := a.rescale c
  have prep := as_prepared rd
  have dim := (projected_dimension _ _ _ _ _ _ rd fn).trans (A.win.dim f hf)
  have tiny := silent_limit rd.core safe (no_raw _ fn rd dim free)
  have small := fifteen rd.core A.size tiny
  have d : finrank K (fullZ B η) = 7 := (full_dim_rescale a η A.win.prep.hη c).trans seven
  have four := span_at_seven rd A.size d.ge
  let _ : AddCommGroup (planeValues B η) := Submodule.addCommGroup (R:=K) (M:=FullOutput B η) _
  have df : finrank K (coordinateHyperplane η) = 3 := Nat.add_right_cancel (hyper_dim _ prep.hη)
  have wide : 7 ≤ finrank K (fullTable B η).range := by
    rw [LinearMap.finrank_range_of_inj (table_inj prep),d]
  obtain ⟨h,hn,φ,pn,z,e⟩ := seven_contains (K:=K) (Y:=planeValues B η)
    (F:=coordinateHyperplane η) four df _ wide
  exact ⟨B,⟨⟨prep,A.size,rd.av,small,h,hn,φ,pn,z,e⟩⟩⟩

end
end Length39
#print axioms Length39.decomposable
