module

public import Apply334

@[expose] public section

/-! For every V two independent members D of the fixed pencil
satisfy range(VD) = range(V). -/
namespace Rank334
open MMRank Matrix Module Rank344
noncomputable section
variable {K : Type*} [Field K] [IsAlgClosed K]
variable (L : PencilSpace K) (V : Matrix (Fin 3) (Fin 4) K)

omit [IsAlgClosed K] in
theorem full_of_avoid (D : Col K) (hd : D ∈ L.space) (dn : D ≠ 0)
    (x : S K) (hx : x ∈ V.mulVecLin.ker) (miss : x ∉ D.range) :
    (rowMap D V).range = V.mulVecLin.range := by
  have eq : D.range ⊔ Submodule.span K {x} = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    rw [Submodule.finrank_sup_span_singleton miss,LinearMap.finrank_range_of_inj (L.inj D hd dn)]
    simp [P,S]
  apply le_antisymm (LinearMap.range_comp_le_range _ _)
  rintro _ ⟨y,rfl⟩
  have mem : y ∈ D.range ⊔ Submodule.span K {x} := by rw [eq];exact Submodule.mem_top
  obtain ⟨_,⟨z,rfl⟩,_,hx',rfl⟩ := Submodule.mem_sup.mp mem
  obtain ⟨c,rfl⟩ := Submodule.mem_span_singleton.mp hx'
  rw [map_add,map_smul,LinearMap.mem_ker.mp hx,smul_zero,add_zero]
  exact ⟨z,rfl⟩

theorem full_pair :
    ∃ D ∈ L.space, D ≠ 0 ∧ (rowMap D V).range = V.mulVecLin.range ∧
    ∃ E ∈ L.space, E ∉ Submodule.span K {D} ∧ (rowMap E V).range = V.mulVecLin.range := by
  classical
  have nk : V.mulVecLin.ker ≠ ⊥ := LinearMap.ker_ne_bot_of_finrank_lt (by simp)
  obtain ⟨x,hx,xn⟩ := V.mulVecLin.ker.ne_bot_iff.mp nk
  obtain ⟨D,hd,dn,E,he,en⟩ := L.choose_pair
  obtain ⟨p,_,hp⟩ := L.avoid D E hd dn he en x xn ∅
  obtain ⟨q,qp,hq⟩ := L.avoid D E hd dn he en x xn {p}
  have diff : p ≠ q := by simpa [eq_comm] using qp
  have mp := L.at_mem D E hd he p
  have mq := L.at_mem D E hd he q
  have pn := PencilSpace.at_ne D E en p
  have qn := PencilSpace.at_ne D E en q
  refine ⟨_,mp,pn,full_of_avoid L V _ mp pn x hx hp,_,mq,?_,full_of_avoid L V _ mq qn x hx hq⟩
  intro h
  have sub := (Submodule.span_singleton_le_iff_mem _ _).mpr h
  have eq := L.at_span D E hd dn he en p q diff
  rw [sup_eq_left.mpr sub] at eq
  have d := L.dim
  rw [← eq,finrank_span_singleton pn] at d
  omega

omit [IsAlgClosed K] in
theorem rank_drop (D : Col K) (hd : D ∈ L.space) (dn : D ≠ 0)
    (defect : ¬ (rowMap D V).range = V.mulVecLin.range) :
    V.mulVecLin.ker ≤ D.range := by
  intro x hx
  by_contra miss
  exact defect (full_of_avoid L V _ hd dn x hx miss)

end
end Rank334

#print axioms Rank334.full_pair
