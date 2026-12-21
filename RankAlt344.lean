module

public import ReadingZero344
public import CombinedColumns344

@[expose] public section

/-! A five-space in a pencil would concentrate every middle label
of rank at least two on a common column plane. -/
namespace Rect33.Low
open Matrix Module MMRank Projection44 Rank344 Rank39
noncomputable section
open scoped Classical
variable {K I : Type*} [Field K] [Fintype I]
variable {a : Rect K I} {η : V K}
local instance : AddCommGroup (planeValues a η) :=
  Submodule.addCommGroup (R:=K) (M:=FullOutput a η) _


theorem lift_one (n : Normal a η) (i : I)
    (low : finrank K (restrictedRows a η i).range ≤ 1) :
    (a.V i).rank ≤ 1 := by
  let L := coordinateOrthogonal (restrictedRows a η i).range
  have d : 3 ≤ finrank K L := by
    unfold L
    rw [finrank_coordinateOrthogonal,Fintype.card_fin]
    omega
  have sub : L.map (a.V i).mulVecLin ≤ Submodule.span K {η} := by
    rintro _ ⟨x,hx,rfl⟩
    apply pair_span
    intro g
    change g.val ⬝ᵥ (a.V i *ᵥ x) = 0
    rw [dotProduct_mulVec]
    exact hx _ ⟨g,rfl⟩
  have out : η ∉ (a.V i).mulVecLin.range := by
    intro h
    have le := Submodule.finrank_mono sub
    rw [← (Submodule.equivMapOfInjective _ (n.regular i h) _).finrank_eq,
      finrank_span_singleton n.nonzero] at le
    omega
  have kill : L ≤ (a.V i).mulVecLin.ker := by
    intro x hx
    obtain ⟨c,hc⟩ := Submodule.mem_span_singleton.mp
      (sub (Submodule.mem_map_of_mem hx))
    by_cases cn : c = 0
    · rw [LinearMap.mem_ker,← hc,cn,zero_smul]
    exact (out (((a.V i).mulVecLin.range.smul_mem_iff cn).mp ⟨x,hc.symm⟩)).elim
  have r := (a.V i).mulVecLin.finrank_range_add_finrank_ker
  rw [Module.finrank_fintype_fun_eq_card,Fintype.card_fin] at r
  have k := d.trans (Submodule.finrank_mono kill)
  change finrank K (a.V i).mulVecLin.range ≤ 1
  omega

theorem five_impossible [IsAlgClosed K] (p : Pencil a η) (five : finrank K (Z a η) = 5)
    (hr : Fintype.card I = 32) (safe : combinedGeneric a η) : False := by
  obtain ⟨l,eq⟩ := eqn p five
  obtain ⟨t,tn,common⟩ := common_slot p l eq
  apply impossible_pair hr safe t tn
  intro i
  by_cases h : finrank K (restrictedRows a η i).range ≤ 1
  · exact Or.inr (lift_one p.n i h)
  left
  obtain ⟨g,hg,gn⟩ := (restrictedRows a η i).ker.ne_bot_iff.mp (by
    apply Submodule.one_le_finrank_iff.mp
    have r := (restrictedRows a η i).finrank_range_add_finrank_ker
    have upper := projected_two p l eq i
    have hf := hyper_dim η p.n.nonzero
    omega)
  have van : ∀ f : Column a η, l (f.smulRight g) = 0 := by
    intro f
    by_contra non
    apply h
    apply projected_one p i
    intro v hv
    apply reduced_zero l eq hv f g non
    rw [read_row,LinearMap.mem_ker.mp hg,map_zero,map_zero]
  obtain ⟨c,hc⟩ := Submodule.mem_span_singleton.mp (common g van)
  have cn : c ≠ 0 := fun e => gn (by rw [← hc,e,zero_smul])
  have mem : t ∈ (restrictedRows a η i).ker :=
    (Submodule.smul_mem_iff _ cn).mp (by rw [hc];exact hg)
  exact mem

theorem six_no_pencil (p : Pencil a η) (six : finrank K (Z a η) = 6) : False := by
  have eq : (encode a η).range = ⊤ := by
    refine Submodule.eq_top_of_finrank_eq (K:=K) (V:=Target a η) (S:=(encode a η).range) ?_
    rw [LinearMap.finrank_range_of_inj (encode_inj p.n),six,target_size p.n.nonzero,p.dim]
  let _ : Nontrivial (Column a η) := Module.nontrivial_of_finrank_pos
    (show 0 < finrank K (Column a η) by rw [column_dim p];decide)
  obtain ⟨f,fn⟩ := exists_ne (0 : Column a η)
  exact no_pure p f fn (fun _ => by rw [eq];exact Submodule.mem_top)

theorem only_four_or_six [IsAlgClosed K] (hr : Fintype.card I = 32) (w : Window a η)
    (safe : combinedGeneric a η) :
    (finrank K (Z a η) = 4 ∧ finrank K (D a η) = 4 ∧ finrank K (E a η) = 6) ∨
    (finrank K (Z a η) = 6 ∧ finrank K (D a η) = 2 ∧ finrank K (E a η) = 4) := by
  have lo := w.low
  have hi := w.high
  have s := w.sum
  have g := w.growth
  have c := w.cap
  by_cases nz : 5 ≤ finrank K (Z a η)
  · by_cases he : 5 ≤ finrank K (E a η)
    · have p := pencil w.n nz he
      by_cases five : finrank K (Z a η) = 5
      · exact (five_impossible p five hr safe).elim
      exact (six_no_pencil p (by omega)).elim
    right
    omega
  left
  omega

end
end Rect33.Low

#print axioms Rect33.Low.only_four_or_six

