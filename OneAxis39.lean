module

public import ReadClass39

@[expose] public section

/-! Any supported first-column direction must agree with each
label direction if at most three labels lie outside that class. -/
namespace Length39
open Matrix Module MMRank Projection44 Rank38 Square39 Moving39 Rank344 Five39 High39
noncomputable section
variable {K I : Type*} [Field K] [Fintype I]
variable {a : Square K I} {η : V K} {J : Chart K} {u : P3 K}
variable {S : Set (V K)} {f g r s : V K}
variable {R : Test K} {n : ℕ}

variable {p : V K}

theorem same_pts (i j : I) (h : same a η i j) : pts a η i = pts a η j := by
  funext k
  have e := h (Pi.single k 1)
  rw [words_apply,words_apply,single_dotProduct,single_dotProduct,one_mul,one_mul] at e
  exact e

theorem pts_nonzero (prep : Prepared a η) (i : I) : pts a η i ≠ 0 := by
  obtain ⟨u,hu⟩ := unit_row prep
  intro e
  have h : words a η u i = 1 := congrFun hu i
  rw [words_apply,e,dotProduct_zero] at h
  exact zero_ne_one h

theorem all_same_matrix (prep : Prepared a η) (i : I)
    (zi : words a η r i = 0) (few : (outsideClass a η r i).ncard ≤ 3)
    (eq : ∀ j, words a η r j = 0 → same a η i j → a.U j = a.U i)
    (pn : p ≠ 0) (core : p ∈ groupCore a {j | words a η r j = 0}) :
    p ∈ Submodule.span K {pts a η i} := by
  classical
  let G := {j | words a η r j = 0}
  let L := Submodule.span K (a.U '' G)
  have lo : a.U '' G ⊆ insert (a.U i) (a.U '' outsideClass a η r i) := by
    rintro _ ⟨j,hj,rfl⟩
    by_cases h : same a η i j
    · exact Or.inl (eq _ hj h)
    exact Or.inr ⟨j,⟨hj,h⟩,rfl⟩
  have width : finrank K L ≤ 4 := by
    have hi := finrank_span_le_card (R:=K) (a.U '' G)
    rw [Set.toFinset_card,Set.fintypeCard_eq_ncard] at hi
    exact hi.trans ((Set.ncard_le_ncard lo).trans ((Set.ncard_insert_le _ _).trans
      (Nat.add_le_add_right ((Set.ncard_image_le (s:=outsideClass a η r i) (f:=a.U)).trans few) 1)))
  let T : V K →ₗ[K] M4 K := vecMulVecBilin K K p
  have inj : Function.Injective T := (injective_iff_map_eq_zero _).mpr
    (fun y h => ((outerProduct_eq_zero_iff p y).mp h).resolve_left pn)
  have sub : T.range ≤ L := by rintro _ ⟨x,rfl⟩;exact core x
  have hit := Submodule.eq_of_le_of_finrank_le sub
    (by rw [LinearMap.finrank_range_of_inj inj,show finrank K (V K) = 4 by simp [V]];exact width)
  obtain ⟨v,hv⟩ := hit.ge (show a.U i ∈ L from Submodule.subset_span ⟨i,zi,rfl⟩)
  have rel : pts a η i ∈ Submodule.span K {p} := by
    change a.U i *ᵥ η ∈ _
    rw [← hv]
    change vecMulVec p v *ᵥ η ∈ _
    rw [vecMulVec_mulVec,op_smul_eq_smul]
    exact Submodule.mem_span_singleton.mpr ⟨_,rfl⟩
  have span := Submodule.eq_of_le_of_finrank_le ((Submodule.span_singleton_le_iff_mem _ _).mpr rel)
    (by rw [finrank_span_singleton (pts_nonzero prep i),finrank_span_singleton pn])
  exact span.ge (Submodule.subset_span (Set.mem_singleton p))

theorem on_axis (prep : Prepared a η) (i : I)
    (zi : words a η r i = 0) (few : (outsideClass a η r i).ncard ≤ 3)
    (pn : p ≠ 0) (core : p ∈ groupCore a {j | words a η r j = 0}) :
    p ∈ Submodule.span K {pts a η i} := by
  classical
  by_cases all : ∀ j, words a η r j = 0 → same a η i j → a.U j = a.U i
  · exact all_same_matrix prep i zi few all pn core
  push Not at all
  obtain ⟨l,_,hl,ne⟩ := all
  by_contra out
  obtain ⟨x,xp,xi⟩ := unit_separate _ _ out
  let L := Submodule.span K {pts a η i}
  have both (j : I) (h : same a η i j) (e : a.U j ≠ a.U i) :
      (a.U j).transpose ∈ matricesInto (S:=Fin 4) L ∧
        (a.U i).transpose ∈ matricesInto (S:=Fin 4) L := by
    have eq : a.U j *ᵥ η = a.U i *ᵥ η := (same_pts i j h).symm
    exact common_columns _ _ η _ (pts_nonzero prep i) eq rfl e
      (prep.hdir j i (by intro u w; rw [eq,mul_comm]))
  have zero (j : I) (h : same a η i j) : x ᵥ* a.U j = 0 := by
    have sub : (a.U j).transpose ∈ matricesInto (S:=Fin 4) L := by
      by_cases e : a.U j = a.U i
      · rw [e];exact (both l hl ne).2
      exact (both j h e).1
    funext k
    have hh := (mem_matricesInto _ _).mp sub ⟨Pi.single k 1,rfl⟩
    rw [vecMulLinear_apply,vecMul_transpose] at hh
    obtain ⟨c,hc⟩ := Submodule.mem_span_singleton.mp hh
    have e := congrArg (fun y => x ⬝ᵥ y) hc
    simp only [dotProduct_smul,xi,smul_zero,dotProduct_mulVec,dotProduct_single,mul_one] at e
    exact e.symm
  let P := Submodule.span K (a.U '' outsideClass a η r i)
  let T : M4 K →ₗ[K] V K := vecMulBilin K K x
  have le : Submodule.span K (a.U '' {j | words a η r j = 0}) ≤ (P.map T).comap T := by
    apply Submodule.span_le.mpr
    rintro _ ⟨j,hj,rfl⟩
    change x ᵥ* a.U j ∈ P.map T
    by_cases h : same a η i j
    · rw [zero j h];exact Submodule.zero_mem _
    exact ⟨a.U j,Submodule.subset_span ⟨j,⟨hj,h⟩,rfl⟩,rfl⟩
  have top : P.map T = ⊤ := by
    apply top_unique
    intro y _
    have h : x ᵥ* vecMulVec p y ∈ P.map T := le (core y)
    rwa [vecMul_vecMulVec,xp,one_smul] at h
  have hi := finrank_span_le_card (R:=K) (a.U '' outsideClass a η r i)
  rw [Set.toFinset_card,Set.fintypeCard_eq_ncard] at hi
  have width : finrank K P ≤ 3 := hi.trans ((Set.ncard_image_le (s:=outsideClass a η r i) (f:=a.U)).trans few)
  have bad := (Submodule.finrank_map_le T P).trans width
  rw [top,finrank_top,show finrank K (V K) = 4 by simp [V]] at bad
  contradiction

end
end Length39
