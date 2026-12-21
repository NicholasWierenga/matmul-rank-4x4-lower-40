module

public import SaturationAtThree
public import NotStable

@[expose] public section

/-! A full conductor of dimension three is incompatible with a
generic projected conductor of dimension six. -/
namespace High39.Growth
open Matrix Module MMRank Projection44 Rank38 Square39 Moving39 Rank344 Five39
noncomputable section
variable {K I : Type*} [Field K] [Fintype I]
variable {M B : Submodule K (I → K)}

variable {a : Square K I} {η : V K} {S : Set (V K)} {n : ℕ}

theorem if_three (prep : Prepared a η) (hr : Fintype.card I = 38)
    (low : finrank K (fullZ a η) ≤ 3) : 16 ≤ finrank K (allProducts a η) := by
  have bound := full_product_lower prep
  by_contra! small
  have hm : finrank K (Rank344.M a η) = 4 := by
    rw [Rank344.M,a.finrank_alphaOn,show finrank K (coordinateHyperplane η) = 3 from
      Nat.add_right_cancel (hyper_dim _ prep.hη),Fintype.card_fin]
  have eq : finrank K (allProducts a η) = 15 := by omega
  exact not_stable prep hr (stable_of_small (B0 a η) hm prep.h1 (all_active prep) prep.hnz
    (b_dim _ _ prep.hη) eq low)

theorem four_at_six [Infinite K] (G : Window a η S 6) (hr : Fintype.card I = 38) :
    4 ≤ finrank K (fullZ a η) := by
  have lo := G.defect_number
  by_contra! small
  obtain ⟨c,p,h⟩ := equality_row G (by omega)
  have low := if_three p hr (by rw [full_dim_rescale a η G.prep.hη c];omega)
  omega

theorem after_three [IsAlgClosed K] (a : Square K I) (hn : a.toCoefficients.NonzeroTerms)
    (hr : Fintype.card I = 38) :
    ∃ b : Square K I, ∃ θ T m, Maximal b θ ∧ Thin b θ ∧ Window b θ T m ∧
      ((m = 6 ∧ finrank K (fullZ b θ) ∈ ({4,5} : Set ℕ)) ∨
       (m = 7 ∧ finrank K (fullZ b θ) ∈ ({5,6,7} : Set ℕ)) ∨
       (m = 8 ∧ finrank K (fullZ b θ) = 7)) := by
  obtain ⟨b,θ,T,m,mx,thin,G,lo,hi,h,_,ub,eq⟩ := after_seven a hn hr
  refine ⟨b,θ,T,m,mx,thin,G,?_⟩
  have six (e : m = 6) := four_at_six (e ▸ G) hr
  have eight (e : m = 8) := eight_forces_seven (e ▸ G) hr thin
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff]
  omega

end
end High39.Growth
#print axioms High39.Growth.stable_of_small
#print axioms High39.Growth.if_three
#print axioms High39.Growth.after_three
