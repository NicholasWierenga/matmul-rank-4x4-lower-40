module

public import Anchor334
public import Affine334

@[expose] public section

/-! Infinitely many pencil values of the reference label are
full rank on the image plane and move at least one line there. -/
namespace Rank334.Anchor
open MMRank Matrix Module Rank344 PencilSpace
noncomputable section
variable {K I : Type*} [Field K] [Fintype I]
variable {a : Alg K I} {L : PencilSpace K} (p : Anchor a L)

def Good (D : Col K) := (p.A D).range = p.X ∧ Moves p.X (p.A D)

variable [IsAlgClosed K] (D E : Col K) (hd : D ∈ L.space) (dn : D ≠ 0)
    (he : E ∈ L.space) (en : E ∉ Submodule.span K {D})

include hd dn he en

omit [IsAlgClosed K] in
theorem apart (c d : K) (ne : c ≠ d) : atPoint D E d ∉ Submodule.span K {atPoint D E c} := by
  intro h
  have eq := L.at_span D E hd dn he en c d ne
  rw [sup_eq_left.mpr ((Submodule.span_singleton_le_iff_mem _ _).mpr h)] at eq
  have r := L.dim
  rw [← eq,finrank_span_singleton (at_ne D E en c)] at r
  omega

theorem many (F : Finset K) : ∃ s : K, s ∉ F ∧ p.Good (atPoint D E s) := by
  classical
  let V := a.V p.i
  have nk : V.mulVecLin.ker ≠ ⊥ := LinearMap.ker_ne_bot_of_finrank_lt (by simp)
  obtain ⟨x,hx,xn⟩ := V.mulVecLin.ker.ne_bot_iff.mp nk
  obtain ⟨s,hs,ms⟩ := L.avoid D E hd dn he en x xn F
  obtain ⟨t,ht,mt⟩ := L.avoid D E hd dn he en x xn (insert s F)
  rw [Finset.mem_insert,not_or] at ht
  have sm := L.at_mem D E hd he s
  have tm := L.at_mem D E hd he t
  have fs := p.full _ sm (full_of_avoid L V _ sm (at_ne D E en s) x hx ms)
  have ft := p.full _ tm (full_of_avoid L V _ tm (at_ne D E en t) x hx mt)
  by_cases m : Moves p.X (p.A (atPoint D E s))
  · exact ⟨s,hs,fs,m⟩
  exact ⟨t,ht.2,ft,Classical.byContradiction (fun n =>
    p.not_both_scalar _ _ sm tm (apart D E hd dn he en _ _ (Ne.symm ht.1)) fs ft m n)⟩

omit hd dn he en in
theorem three_good :
    ∃ D ∈ L.space, D ≠ 0 ∧ p.Good D ∧
    ∃ E ∈ L.space, E ∉ Submodule.span K {D} ∧ p.Good E ∧
    ∃ F ∈ L.space, F ∉ Submodule.span K {D} ∧ F ∉ Submodule.span K {E} ∧ p.Good F := by
  classical
  obtain ⟨D,hd,dn,E,he,en⟩ := L.choose_pair
  obtain ⟨s,_,gs⟩ := p.many D E hd dn he en ∅
  obtain ⟨t,ts,gt⟩ := p.many D E hd dn he en {s}
  obtain ⟨u,us,gu⟩ := p.many D E hd dn he en {s,t}
  simp only [Finset.mem_insert,Finset.mem_singleton,not_or] at ts us
  have hm := L.at_mem D E hd he
  have out := apart D E hd dn he en
  exact ⟨_,hm s,at_ne D E en s,gs,_,hm t,out s t (Ne.symm ts),gt,
    _,hm u,out s u (Ne.symm us.1),out t u (Ne.symm us.2),gu⟩

end
end Rank334.Anchor

#print axioms Rank334.Anchor.three_good
