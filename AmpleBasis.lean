module

public import WideOverlap
public import FrameWitness

@[expose] public section

/-! Every ample configuration supplies an off-conic witness. -/
namespace Square39
open Matrix Module MMRank Projection44
noncomputable section
variable {K I : Type*} [Field K] [Fintype I]
variable (a : Square K I)

open Rank38
theorem ample_basis (p : I → V K) (hit : ample p) :
    ∃ e : V K ≃ₗ[K] V K, ∃ b : Fin 4 → I, ∀ i, e (Pi.single i 1) = p (b i) := by
  classical
  have full : Submodule.span K (Set.range (p)) = ⊤ := by
    by_contra h
    obtain ⟨v,_,hv⟩ := IsConcreteLE.exists_of_lt (lt_top_iff_ne_top.mpr h)
    obtain ⟨φ,hφ,hs⟩ := Submodule.exists_le_ker_of_notMem hv
    have nz : φ ≠ 0 := fun he => hφ (by rw [he]; rfl)
    obtain ⟨i,hi,_⟩ := ample_test p hit φ nz ⊥ (by rw [finrank_bot];decide)
    exact hi (hs (Submodule.subset_span (Set.mem_range_self i)))
  obtain ⟨J,b,hi,hs,hl⟩ := exists_linearIndependent' K (p)
  let : Finite J := Finite.of_injective b hi
  let : Fintype J := Fintype.ofFinite J
  have card : Fintype.card (Fin 4) = Fintype.card J := by
    have h := finrank_span_eq_card hl
    rw [hs,full,finrank_top,Module.finrank_fintype_fun_eq_card] at h
    exact h
  let e := Fintype.equivOfCardEq card
  let p := p ∘ (b ∘ e)
  let T : V K →ₗ[K] V K := Fintype.linearCombination K p
  have hli : LinearIndependent K p := hl.comp e e.injective
  have inj : Function.Injective T := by
    apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    intro x hx
    funext i
    exact Fintype.linearIndependent_iff.mp hli x (by
      rw [← Fintype.linearCombination_apply]
      exact hx) i
  refine ⟨LinearEquiv.ofBijective T ⟨inj,LinearMap.injective_iff_surjective.mp inj⟩,
    b ∘ e,?_⟩
  intro i
  change Fintype.linearCombination K p (Pi.single i 1) = p i
  simp [Fintype.linearCombination_apply,Pi.single_apply]



theorem ample_frame (p : I → V K) (hit : ample p) :
    ∃ e : V K ≃ₗ[K] V K, ∃ b : Fin 4 → I, (∀ i, e (Pi.single i 1) = p (b i)) ∧
      ∃ i j, witness (e.symm (p i)) (e.symm (p j)) := by
  classical
  obtain ⟨e,b,hb⟩ := ample_basis _ hit
  let φ : V K →ₗ[K] K := (LinearMap.proj 0).comp e.symm.toLinearMap
  let w : V K := Pi.single 0 1
  have hn : φ ≠ 0 := by
    intro h
    have he : e.symm (e w) 0 = 0 := DFunLike.congr_fun h (e w)
    simp [w] at he
  let F := Submodule.span K {w}
  have fd : finrank K (F.map e.toLinearMap) ≤ 2 := by
    rw [e.finrank_map_eq,show finrank K F = 1 from finrank_span_singleton
      (by intro hz;simpa [w] using congrFun hz 0)]
    decide
  obtain ⟨i,hi,ix⟩ := ample_test p hit φ hn _ fd
  let x := e.symm (p i)
  have xn : x ∉ F := fun h => ix ⟨x,h,e.apply_symm_apply _⟩
  let L := Submodule.span K {w,x}
  have ld : finrank K (L.map e.toLinearMap) ≤ 2 := by
    rw [e.finrank_map_eq]
    have le := finrank_span_le_card (R := K) ({w,x} : Set (V K))
    rw [Set.toFinset_card,Set.fintypeCard_eq_ncard] at le
    have h := le.trans (Set.ncard_insert_le w {x})
    rw [Set.ncard_singleton] at h
    exact h
  obtain ⟨j,hj,jy⟩ := ample_test p hit φ hn _ ld
  have yn : e.symm (p j) ∉ L := fun h => jy ⟨_,h,e.apply_symm_apply _⟩
  obtain ⟨σ,hs⟩ := has_witness x _ hi hj xn yn
  refine ⟨(permute σ).symm.trans e,b ∘ σ,?_,i,j,hs⟩
  intro k
  rw [LinearEquiv.trans_apply,permuted_basis]
  exact hb _

end
end Square39
