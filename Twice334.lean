module

public import Once334
public import Shared334

@[expose] public section

/-! Apply the rank drop twice. At the first dropped value D, all
contributing labels have the same kernel line. At a second dropped
value F their second coefficients must all lose rank. This forces
a common zero in alternating reconstruction. -/
namespace Rank334
open MMRank Matrix Module Rank344
noncomputable section
variable {K I : Type*} [Field K] [Fintype I] [IsAlgClosed K]
variable (a : Alg K I) (hr : Fintype.card I = 26)
include hr

theorem exclude_three (L : PencilSpace K) (h : Dense (Chosen a L 3)) : False := by
  obtain ⟨p⟩ := anchor_exists hr h
  obtain ⟨B,hB,bn,_⟩ := L.choose_pair
  obtain ⟨D,hd,dn,lo,_⟩ := p.pick_drop h hr B hB bn
  obtain ⟨F,hf,fn,low,q,qm,qn,z⟩ := p.pick_drop h hr D hd dn
  obtain ⟨x,xn,zero⟩ := shared_zero L F hf fn a h
  obtain ⟨i,y,hy⟩ := p.outside D hd dn x xn
  have active : p.Carries D i := ⟨x,y,hy⟩
  have kill := zero i (p.both h hr D hd i active)
    (p.all_drop h hr D hd lo F hf low q qm qn z i active) D hd
  exact hy (by rw [kill,LinearMap.zero_apply]; exact p.X.zero_mem)

theorem only_two : ∃ L : PencilSpace K, Dense (Chosen a L 2) := by
  rcases pencil_cases a hr with e|⟨L,h⟩
  · exact e
  exact (exclude_three a hr L h).elim

theorem six_atoms :
    ∃ t : Fin 6 → a.PhysicalAtom, Function.Injective (fun j => (t j).support) ∧
      Pairwise (fun i j => Disjoint (t i).support (t j).support) := by
  obtain ⟨L,h⟩ := only_two a hr
  obtain ⟨η,u,w,z,_⟩ := h.exists
  obtain ⟨d,e⟩ := six_eq _ _ w z
  have f := zero_growth_atoms _ _ w (e.trans d.symm)
  rw [e] at f
  obtain ⟨t,ht,_⟩ := f
  let s := fun j => unscale a u (t j)
  have hs : Function.Injective (fun j => (s j).support) := by
    intro j k eq
    apply ht
    exact (unscale_support a u (t j)).symm.trans (eq.trans (unscale_support a u (t k)))
  exact ⟨s,hs,ExactAlgorithm.PhysicalAtom.pairwise_disjoint_support s hs⟩

end
end Rank334

#print axioms Rank334.only_two
#print axioms Rank334.six_atoms
