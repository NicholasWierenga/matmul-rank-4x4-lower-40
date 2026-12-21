module

public import QuotientRead344
public import Lost344

@[expose] public section

/-! A common kernel row over a two-dimensional argument plane. -/
namespace Rect33.Eighteen
open Matrix Module MMRank Projection44 Rank344 Rank39
noncomputable section
open scoped Classical
variable {K I : Type*} [Field K] [Fintype I] {a : Rect K I} {η : V K}


local instance : AddCommGroup (planeValues a η) :=
  Submodule.addCommGroup (R:=K) (M:=FullOutput a η) _

variable [IsAlgClosed K] (hr : Fintype.card I = 32) (n : Normal a η)
    (z : 7 ≤ finrank K (Z a η)) (four : finrank K (planeValues a η) = 4)
    (dim : finrank K (dualTest a η).range = 18)
include hr n z four dim

theorem row_plane :
    ∃ (b : V K) (H : Submodule K (Three K)),
      b ≠ 0 ∧ finrank K H = 2 ∧ ∀ v ∈ H, response a η v b = 0 := by
  obtain ⟨u,b,un,bn,hb⟩ := lost_row hr n z four dim
  have low := (high_zero hr n z).2
  have hs := hidden_size n low u un (G:=missing a η u) (fun _ h => h)
  have kill : ∀ v, quotientRead a η b v b = 0 := by
    intro v
    change (rowPart a η b).mkQ (normalizedRead a η v b) = 0
    exact (Submodule.Quotient.mk_eq_zero _).mpr ⟨v,rfl⟩
  have high := at_least_three (quotientRead a η b) b bn kill (quotient_low n hb hs)
  rw [Submodule.finrank_quotient,four] at high
  have cap (v : Three K) (vn : v ≠ 0) : finrank K (response a η v).ker ≤ 1 := by
    rw [response_kernel]
    have hf : finrank K (coordinateHyperplane η) = 3 := by have := hyper_dim η n.nonzero;omega
    exact capacity _ (a.secondConductorIntoFamily_nz η n.nonzero n.one n.nz)
      (show finrank K (V K) = 4 by simp [V]) hf z v vn
  have non : rowPart a η b ≠ ⊥ := by
    intro he
    apply no_entire bn _ cap n hr
    intro v
    have h : normalizedRead a η v b ∈ rowPart a η b := ⟨v,rfl⟩
    rw [he,Submodule.mem_bot] at h
    exact congrArg Subtype.val h
  have pos := Submodule.one_le_finrank_iff.mpr non
  have one : finrank K (rowPart a η b) = 1 := by omega
  let F := (normalizedRead a η).flip b
  have df := F.finrank_range_add_finrank_ker
  rw [show finrank K F.range = 1 from one,show finrank K (Three K) = 3 by simp [Three]] at df
  exact ⟨b,F.ker,bn,by omega,fun _ h => congrArg Subtype.val (LinearMap.mem_ker.mp h)⟩

end
end Rect33.Eighteen

#print axioms Rect33.Eighteen.row_plane

