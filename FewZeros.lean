module

public import TwoLeft

@[expose] public section

/-! A blocked parameter plane has a row vanishing at at most
three labels. At that row the dual evaluation recovers all four
dimensions of the output. -/
namespace High39.Transfer
open Matrix Module MMRank Projection44 Rank38 Square39 Moving39 Rank344 Five39 High39.Planes
noncomputable section
variable {K I : Type*} [Field K] [Fintype I]
variable {a : Square K I} {η : V K} {J : Chart K} {u : P3 K}
variable {S : Set (V K)} {f g r s : V K}
variable {R : Test K} {b : V K}

theorem few_zeros [Infinite K] (rd : Ready a η J R f) (hr : Fintype.card I = 38)
    (P : Submodule K (P3 K)) (dim : finrank K P = 2) :
    ∃ u ∈ P, u ≠ 0 ∧ {i | word a η J u i = 0}.ncard ≤ 3 := by
  classical
  let L := fun i => P.comap (LinearMap.id : End K (P3 K)) ⊓
    ((LinearMap.proj i).comp (word a η J)).ker
  let T := {i | ¬ P ≤ L i}
  let A := fun i : T => (L i.val).comap P.subtype
  have proper (i : T) : A i ≠ ⊤ := by
    intro h
    apply i.property
    intro x hx
    exact (show (⟨x,hx⟩ : P) ∈ A i from h.ge trivial)
  obtain ⟨u,hu⟩ := Submodule.exists_forall_notMem_of_forall_ne_top A proper
  have all (i : I) (hi : word a η J u.val i = 0) (v : P3 K) (hv : v ∈ P) :
      word a η J v i = 0 := by
    by_cases h : P ≤ L i
    · exact (h hv).2
    exact (hu ⟨i,h⟩ ⟨u.property,hi⟩).elim
  have un : u.val ≠ 0 := by
    intro z
    obtain ⟨x,hx,xn⟩ := P.ne_bot_iff.mp (Submodule.one_le_finrank_iff.mp (by omega))
    apply xn
    apply word_injective a η J rd.core.hη (rows_inj _ _ rd.core.hR)
    rw [map_zero]
    funext i
    exact all i (by rw [z,map_zero];rfl) _ hx
  refine ⟨u.val,u.property,un,plane_missing38 a η J R f rd hr _ ?_⟩
  rintro i hi j hj _ ⟨v,rfl⟩
  obtain ⟨r,hr'⟩ := rd.core.h1
  have out : r ∉ P := by
    intro h
    have eq := all i hi r h
    rw [hr'] at eq
    exact one_ne_zero eq
  have top : P ⊔ Submodule.span K {r} = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    rw [Submodule.finrank_sup_span_singleton out,dim]
    simp [P3]
  obtain ⟨x,hx,y,hy,rfl⟩ := Submodule.mem_sup.mp (top.ge (show v ∈ (⊤ : Submodule K (P3 K)) from trivial))
  obtain ⟨c,rfl⟩ := Submodule.mem_span_singleton.mp hy
  rw [map_add,map_smul,Pi.add_apply,Pi.add_apply,all i hi x hx,all j hj x hx,hr']
  rfl

theorem full_eval [Infinite K] (hn : a.toCoefficients.NonzeroTerms) (hr : Fintype.card I = 38)
    (bn : b ≠ 0) (few : {i | words a η r i = 0}.ncard ≤ 3) :
    finrank K (evaluatedDual a η r b) = 4 := by
  have bot : coordinateOrthogonal (evaluatedDual a η r b) = ⊥ := by
    apply eq_bot_iff.mpr
    intro p hp
    exact empty_at_four hn hr _ (few.trans (by decide)) p
      (simple_in_core a _ p b bn ((Coefficients.mem_supportedTests _ _ _).mp (supported_at p hp)))
  have e := congrArg (coordinateOrthogonal (K:=K)) bot
  rw [coordinateOrthogonal_involutive] at e
  rw [e,finrank_coordinateOrthogonal,finrank_bot,Fintype.card_fin]

end
end High39.Transfer
