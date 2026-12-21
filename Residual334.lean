module

public import Coeffs334

@[expose] public section

/-! A rank-one input supported away from one first atom direction
and a rank-one second input in its dual row can interact only through
the residual labels. -/
namespace Rank334
open MMRank Matrix Module Rank344
noncomputable section
variable {K I : Type*} [Field K] [Fintype I]
variable (a : Alg K I) (t : Fin 4 → a.PhysicalAtom) (f : LastFrame a t)

theorem other_atom_off (i : I) (j k : Fin 4) (jk : k ≠ j)
    (hi : i ∈ (t k).support) : a.V i *ᵥ f.y j = 0 := by
  have hv := (mem_matricesInto _ _).mp ((t k).V_mem hi)
  funext r
  change a.V i r ⬝ᵥ f.y j = 0
  have hm : a.V i r ∈ Submodule.span K {(t k).last} :=
    hv ⟨Pi.single r 1,by simp; rfl⟩
  obtain ⟨c,hc⟩ := Submodule.mem_span_singleton.mp hm
  rw [← hc,smul_dotProduct,f.biorthogonal,ite_eq_right jk,smul_zero]

theorem residual_alive (j : Fin 4) (u : P K) (un : u ≠ 0) (hu : firstAt a (t j) u = 0)
    (x g : P K) (gx : g ⬝ᵥ x ≠ 0) :
    ∃ i, Residual a t i ∧ u ⬝ᵥ (a.U i *ᵥ x) ≠ 0 ∧ (a.V i *ᵥ f.y j) ⬝ᵥ g ≠ 0 := by
  by_contra! none
  have he := a.exact_formula (vecMulVec x u) (vecMulVec (f.y j) g)
  have hzero : vecMulVec (f.y j) g * vecMulVec x u = 0 := by
    rw [he]
    apply Finset.sum_eq_zero
    intro i _
    change (trace (a.U i * vecMulVec x u) * trace (a.V i * vecMulVec (f.y j) g)) • a.W i = 0
    rw [mul_vecMulVec,trace_vecMulVec,mul_vecMulVec,trace_vecMulVec,dotProduct_comm _ u]
    by_cases z : u ⬝ᵥ (a.U i *ᵥ x) = 0
    · rw [z,zero_mul,zero_smul]
    suffices (a.V i *ᵥ f.y j) ⬝ᵥ g = 0 by rw [this,mul_zero,zero_smul]
    by_cases h : Residual a t i
    · exact none i h z
    unfold Residual at h
    push Not at h
    obtain ⟨k,hk⟩ := h
    by_cases e : k = j
    · subst k
      obtain ⟨v,hv⟩ := (t j).U_mem hk
      change vecMulVec (t j).first v = a.U i at hv
      apply (z _).elim
      rw [← hv,vecMulVec_mulVec]
      have q : u ⬝ᵥ (t j).first = 0 := hu
      change u ⬝ᵥ (fun k => (t j).first k * (v ⬝ᵥ x)) = 0
      simpa [dotProduct,← mul_assoc,← Finset.sum_mul] using congrArg (· * (v ⬝ᵥ x)) q
    rw [other_atom_off a t f i j k e hk,zero_dotProduct]
  have yn : f.y j ≠ 0 := by
    intro yz
    have q := f.biorthogonal j j
    simp [yz] at q
  obtain ⟨r,hr⟩ : ∃ r, f.y j r ≠ 0 := by simpa [funext_iff] using yn
  obtain ⟨s,hs⟩ : ∃ s, u s ≠ 0 := by simpa [funext_iff] using un
  rw [vecMulVec_mul_vecMulVec] at hzero
  exact mul_ne_zero hr (mul_ne_zero gx hs) (congrFun (congrFun hzero r) s)

include f in
theorem residual_test (j : Fin 4) (x u : P K) (xn : x ≠ 0)
    (hu : firstAt a (t j) u = 0)
    (zero : ∀ i, Residual a t i → u ⬝ᵥ (a.U i *ᵥ x) = 0) : u = 0 := by
  by_contra un
  obtain ⟨g,hg⟩ := exists_dotProduct_eq_one x xn
  obtain ⟨i,hi,hn,_⟩ := residual_alive a t f j u un hu x g (by rw [hg];exact one_ne_zero)
  exact hn (zero i hi)

theorem residual_detect (j : Fin 4) (g : P K) (gn : g ≠ 0) :
    ∃ i, Residual a t i ∧ (a.V i *ᵥ f.y j) ⬝ᵥ g ≠ 0 := by
  obtain ⟨x,hx⟩ := exists_dotProduct_eq_one g gn
  obtain ⟨u,un,hu,_⟩ := joint_zero a (t j) (t j)
  obtain ⟨i,hi,_,hn⟩ := residual_alive a t f j u un hu x g
    (by rw [dotProduct_comm,hx];exact one_ne_zero)
  exact ⟨i,hi,hn⟩

end
end Rank334

#print axioms Rank334.residual_detect
#print axioms Rank334.residual_test
