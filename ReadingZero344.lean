module

public import RelationFive344

@[expose] public section

/-! Each projected middle label has rank at most two. If every
physical reading at its first plane vanishes, its rank is at most one. -/
namespace Rect33.Low
open Matrix Module MMRank Projection44 Rank344 Rank39
noncomputable section
open scoped Classical
variable {K I : Type*} [Field K] [Fintype I]
variable {a : Rect K I} {η : V K}
local instance : AddCommGroup (planeValues a η) :=
  Submodule.addCommGroup (R:=K) (M:=FullOutput a η) _


abbrev restrictedRows (a : Rect K I) (η : V K) (i : I) :=
  (a.V i).vecMulLinear.domRestrict (coordinateHyperplane η)

theorem read_row (i : I) (u : Three K) (f : Column a η) (g : coordinateHyperplane η) :
    readAt a η i u (f.smulRight g) =
      f (normalizedRead a η u (restrictedRows a η i g)) := by
  rw [read_pure,dotProduct_mulVec,← arrow_val]
  rfl

theorem read_zero {i : I} {u : Three K} (zero : readAt a η i u = 0) :
    (restrictedRows a η i).range ≤ (normalizedRead a η u).ker := by
  rintro _ ⟨g,rfl⟩
  apply LinearMap.mem_ker.mpr
  by_contra non
  obtain ⟨f,fn,_⟩ := Submodule.exists_le_ker_of_notMem
    (show normalizedRead a η u (restrictedRows a η i g) ∉ (⊥ : Submodule K (planeValues a η))
      from non)
  apply fn
  rw [← read_row,zero,LinearMap.zero_apply]

theorem reduced_zero {i : I} {u : Three K}
    (l : Equation a η) (eq : (encode a η).range = l.ker)
    (off : labelForm a η i u = 0)
    (f : Column a η) (g : coordinateHyperplane η) (ne : l (f.smulRight g) ≠ 0)
    (hit : readAt a η i u (f.smulRight g) = 0) : readAt a η i u = 0 := by
  have le : l.ker ≤ (readAt a η i u).ker :=
    eq.ge.trans (read_kills i u ((label_eval _ _ _ _).symm.trans off))
  apply LinearMap.ext
  intro T
  let c := l T / l (f.smulRight g)
  have mem : T + (-c) • f.smulRight g ∈ l.ker := by
    rw [LinearMap.mem_ker,map_add,map_smul,smul_eq_mul,neg_mul,
      show c * _ = _ from div_mul_cancel₀ _ ne,add_neg_cancel]
  have z := LinearMap.mem_ker.mp (le mem)
  rw [map_add,map_smul,hit,smul_zero,add_zero] at z
  exact z

theorem ker_two (p : Pencil a η) (u : Three K) (un : u ≠ 0) :
    finrank K (normalizedRead a η u).ker = 2 := by
  have e := (normalizedRead a η u).finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr (p.onto u un),finrank_top,p.dim,
    show finrank K (V K) = 4 by simp [V]] at e
  omega

theorem projected_two (p : Pencil a η) (l : Equation a η)
    (eq : (encode a η).range = l.ker) (i : I) :
    finrank K (restrictedRows a η i).range ≤ 2 := by
  obtain ⟨f,g,ne⟩ := one_value p l eq
  let H := (labelForm a η i).ker
  let d := ((dotProductBilin K K g.val).comp ((a.V i).mulVecLin.comp (arrow f))).domRestrict H
  have dim : finrank K H = 2 := label_dim p.n i
  obtain ⟨v,hv,vn⟩ := d.ker.ne_bot_iff.mp (LinearMap.ker_ne_bot_of_finrank_lt
    (show finrank K K < finrank K H by rw [dim,finrank_self];decide))
  have zero := reduced_zero (i:=i) (u:=v.val) l eq v.property f g ne (by rw [read_pure];exact hv)
  exact (Submodule.finrank_mono (read_zero zero)).trans_eq
    (ker_two p _ (fun e => vn (Subtype.ext e)))

theorem projected_one [IsAlgClosed K] (p : Pencil a η) (i : I)
    (zero : ∀ v, labelForm a η i v = 0 → readAt a η i v = 0) :
    finrank K (restrictedRows a η i).range ≤ 1 := by
  by_contra! big
  let H := (labelForm a η i).ker
  let L := (restrictedRows a η i).range
  obtain ⟨N,hN⟩ := L.exists_isCompl
  have dh : finrank K H = 2 := label_dim p.n i
  have eq (v : H) (vn : v ≠ 0) : L = (normalizedRead a η v.val).ker := by
    apply Submodule.eq_of_le_of_finrank_le (read_zero (zero _ v.property))
    rw [ker_two p _ (fun e => vn (Subtype.ext e))]
    exact big
  obtain ⟨v,hv,vn⟩ := H.ne_bot_iff.mp (Submodule.one_le_finrank_iff.mp (by omega))
  have dl : finrank K L = 2 := (congrArg (fun P : Submodule K (V K) => finrank K P)
    (eq ⟨v,hv⟩ (fun e => vn (congrArg Subtype.val e)))).trans (ker_two p v vn)
  have dn : finrank K N = 2 := by
    have e := Submodule.finrank_sup_add_finrank_inf_eq L N
    rw [hN.sup_eq_top,hN.inf_eq_bot,finrank_top,finrank_bot,dl,
      show finrank K (V K) = 4 by simp [V]] at e
    omega
  let T := ((normalizedRead a η).domRestrict H).flip.domRestrict N
  have nz (x : N) (u : H) (h : T x u = 0) : x = 0 ∨ u = 0 := by
    by_cases un : u = 0
    · exact Or.inr un
    have mem : x.val ∈ L ⊓ N := ⟨(eq u un).ge (LinearMap.mem_ker.mpr h),x.property⟩
    rw [hN.inf_eq_bot] at mem
    exact Or.inl (Subtype.ext mem)
  let _ : Nontrivial N := Module.nontrivial_of_finrank_pos (by omega : 0 < finrank K N)
  have low := finrank_right_le_one_of_nonsingular_bilinear
    (show finrank K N = finrank K (planeValues a η) from dn.trans p.dim.symm) T nz
  omega

end
end Rect33.Low

#print axioms Rect33.Low.projected_two
#print axioms Rect33.Low.projected_one

