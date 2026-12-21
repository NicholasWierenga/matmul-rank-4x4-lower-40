module

public import Simple334
public import Distinct334
public import Drop334

@[expose] public section

/-! The growing block would have three simple members with distinct
first factors. This excludes growth one at z = 4. -/
namespace Rank334
open MMRank Matrix Module Rank344
noncomputable section
variable {K I : Type*} [Field K] [IsAlgClosed K] [Fintype I]
variable (a : Alg K I) (η : P K)

theorem active_simple (w : Window a η) (live : Live a η)
    (hz : finrank K (Z a η) = 4) (growth : finrank K (E a η) = finrank K (D a η) + 1)
    (u : P K) (G : Set I) (g : Growing a η u G) (i : I) (hi : i ∈ G)
    (t : P K) (ht : word a η t = 1) : simpleAt (sectionMaps a η G) t (label a η i) := by
  let f := label a η i
  have ft : f t = 1 := congrFun ht i
  have fn : f ≠ 0 := fun h => one_ne_zero (ft.symm.trans (DFunLike.congr_fun h t))
  have dh : finrank K f.ker = 2 := by
    have h := Module.Dual.finrank_ker_add_one_of_ne_zero fn
    rw [show finrank K (P K) = 3 by simp [P]] at h
    omega
  have ne : ¬ f.ker ≤ Submodule.span K {u} := by
    intro h
    have d := Submodule.finrank_mono h
    rw [dh,finrank_span_singleton g.nonzero] at d
    omega
  obtain ⟨v,hv,vn⟩ := Set.not_subset.mp ne
  have eq : Submodule.span K {u} ⊔ Submodule.span K {v} = f.ker := by
    apply Submodule.eq_of_le_of_finrank_le
      (sup_le ((Submodule.span_singleton_le_iff_mem _ _).mpr (g.letters i hi))
        ((Submodule.span_singleton_le_iff_mem _ _).mpr hv))
    rw [Submodule.finrank_sup_span_singleton vn,finrank_span_singleton g.nonzero,dh]
  obtain ⟨C,hC,cn,cv⟩ := drop a η w live hz growth u G g i hi v hv
  have sub : f.ker ≤ C.ker := by
    rw [← eq]
    exact sup_le ((Submodule.span_singleton_le_iff_mem _ _).mpr (g.eval C hC))
      ((Submodule.span_singleton_le_iff_mem _ _).mpr cv)
  refine ⟨ft,C,hC,cn,?_⟩
  intro x
  have hx : x - f x • t ∈ f.ker := by
    rw [LinearMap.mem_ker,map_sub,map_smul,ft,smul_eq_mul,mul_one,sub_self]
  have h := LinearMap.mem_ker.mp (sub hx)
  rw [map_sub,map_smul,sub_eq_zero] at h
  exact h

theorem no_four_growth (w : Window a η) (live : Live a η)
    (hz : finrank K (Z a η) = 4) (growth : finrank K (E a η) = finrank K (D a η) + 1) :
    False := by
  obtain ⟨u,G,g,_⟩ := growing a η w growth
  obtain ⟨i,hi,j,hj,k,hk,ij,ik,jk⟩ := distinct_three a η w u G g
  obtain ⟨t,ht⟩ := word_one a η w.toNormal
  have he : 5 ≤ finrank K (E a η) := by have := w.dlow; omega
  have hs := (section_sub a η G).trans (H_sym a η w.nonzero)
  have simple (r) (hr : r ∈ G) := active_simple a η w live hz growth u G g r hr t ht
  exact at_most_two (a.secondConductorIntoFamily η) (no_common a η w he (by omega))
    (sectionMaps a η G) t hs g.dim _ _ _ (simple i hi) (simple j hj) (simple k hk) ij ik jk

theorem atom_floor (w : Window a η) (live : Live a η) :
    ∃ t : Fin 4 → a.PhysicalAtom, Function.Injective (fun j => (t j).support) := by
  have all := cases a η w
  have d := w.dlow
  have de := w.de
  by_cases eq : finrank K (E a η) = finrank K (D a η)
  · have e : D a η = E a η :=
      Submodule.eq_of_le_of_finrank_le (le_mul_of_one_mem _ _ w.one) eq.le
    obtain ⟨t,ht,_⟩ := invariant_atoms a η w (D a η) (conductor_le_of_one_mem _ _ w.one)
      e.symm 4 d
    exact ⟨t,ht⟩
  have growth : finrank K (E a η) = finrank K (D a η) + 1 := by omega
  have n4 : finrank K (Z a η) ≠ 4 := fun h => no_four_growth a η w live h growth
  have ef : finrank K (E a η) - 2 = 4 := by omega
  have t := growth_atoms a η w growth
  rw [ef] at t
  exact t

end
end Rank334

#print axioms Rank334.atom_floor
