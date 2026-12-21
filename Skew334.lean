module

public import Apply334
public import Mathlib.LinearAlgebra.CrossProduct

@[expose] public section

/-! Alternating maps in dimension three are cross products, also
in characteristic two. Nonzero ones have rank two. -/
namespace Rank334
open MMRank Matrix Module Rank344
noncomputable section
variable {K : Type*} [Field K]

theorem wedge_mem (x y : P K) (xn : x ≠ 0) (h : x ⨯₃ y = 0) :
    y ∈ Submodule.span K {x} := by
  obtain ⟨z,hz⟩ := exists_dotProduct_eq_one _ xn
  have eq := cross_cross_eq_smul_sub_smul x y z
  rw [h,map_zero,LinearMap.zero_apply,dotProduct_comm x,hz,one_smul,eq_comm,sub_eq_zero] at eq
  exact Submodule.mem_span_singleton.mpr ⟨_,eq.symm⟩

theorem wedge_ker (x : P K) (xn : x ≠ 0) :
    (crossProduct x).ker = Submodule.span K {x} := by
  apply le_antisymm (fun y h => wedge_mem x y xn h)
  exact (Submodule.span_singleton_le_iff_mem _ _).mpr (cross_self x)

theorem wedge_rank (x : P K) (xn : x ≠ 0) : finrank K (crossProduct x).range = 2 := by
  have h := (crossProduct x).finrank_range_add_finrank_ker
  rw [wedge_ker x xn,finrank_span_singleton xn,show finrank K (P K) = 3 by simp [P]] at h
  omega

theorem wedge_form (T : Module.End K (P K)) (alt : ∀ x, x ⬝ᵥ T x = 0) :
    ∃ x : P K, T = crossProduct x := by
  let e (j : Fin 3) : P K := Pi.single j 1
  have sk (j k : Fin 3) : T (e j) k = - T (e k) j := by
    have h := alt (e j+e k)
    rw [map_add,add_dotProduct,dotProduct_add,dotProduct_add,alt,alt,zero_add,add_zero] at h
    have p : T (e k) j + T (e j) k = 0 := by
      simpa only [e,single_dotProduct,one_mul] using h
    exact eq_neg_of_add_eq_zero_right p
  have di (j : Fin 3) : T (e j) j = 0 := by
    simpa only [e,single_dotProduct,one_mul] using alt (e j)
  let x : P K := ![T (e 1) 2,T (e 2) 0,T (e 0) 1]
  have eq (j : Fin 3) : T (e j) = x ⨯₃ e j := by
    funext k
    have h01 := sk 1 0
    have h12 := sk 2 1
    have h20 := sk 0 2
    rw [cross_apply]
    fin_cases j <;> fin_cases k <;>
      simp [x,di,h01,h12,h20,show ∀ j k, e j k = if k = j then 1 else 0 by
        intro j k;simp [e,Pi.single_apply,eq_comm]]
  refine ⟨x,?_⟩
  apply LinearMap.ext
  intro y
  have rep : (∑ j, y j • e j) = y := by
    funext k
    simp [e,Pi.single_apply]
  conv_lhs => rw [← rep,map_sum]
  conv_rhs => rw [← rep,map_sum]
  simp only [map_smul,eq]

theorem skew_same (A B : Module.End K (P K)) (an : A ≠ 0)
    (ha : ∀ x, x ⬝ᵥ A x = 0) (hb : ∀ x, x ⬝ᵥ B x = 0)
    (h : B.range ≤ A.range) :
    finrank K A.range = 2 ∧ B ∈ Submodule.span K {A} := by
  obtain ⟨x,hx⟩ := wedge_form A ha
  obtain ⟨y,hy⟩ := wedge_form B hb
  have xn : x ≠ 0 := by
    intro z
    exact an (by rw [hx,z,map_zero])
  have ev (w : P K) : x ⬝ᵥ (y ⨯₃ w) = 0 := by
    have hm : (y ⨯₃ w) ∈ (crossProduct x).range := by
      rw [← hx,← hy]
      exact h ⟨w,rfl⟩
    obtain ⟨v,e⟩ := hm
    rw [← e,dot_self_cross]
  have zero : x ⨯₃ y = 0 := by
    funext j
    have e := ev (Pi.single j 1)
    rw [triple_product_permutation,triple_product_permutation,single_dotProduct,one_mul] at e
    exact e
  obtain ⟨c,rfl⟩ := Submodule.mem_span_singleton.mp (wedge_mem x y xn zero)
  rw [hx,hy,map_smul]
  exact ⟨wedge_rank x xn,Submodule.mem_span_singleton.mpr ⟨_,rfl⟩⟩

end
end Rank334

#print axioms Rank334.skew_same
