module

public import Columns39

@[expose] public section

/-! A set not detected by any six quadratic evaluations lies on a
conic. Use three point labels as the coordinate basis and test only
the three remaining mixed coefficients. -/
namespace Rank39
open Matrix Module Projection44 MMRank
noncomputable section
variable {K I : Type*} [Field K] [Fintype I]


variable (u : I → Three K)

theorem basis_of_span (full : Submodule.span K (Set.range u) = ⊤) :
    ∃ e : Three K ≃ₗ[K] Three K, ∃ b : Fin 3 → I, ∀ i, e (Pi.single i 1) = u (b i) := by
  classical
  obtain ⟨J,b,hi,hs,hl⟩ := exists_linearIndependent' K (u)
  let : Finite J := Finite.of_injective b hi
  let : Fintype J := Fintype.ofFinite J
  have card : Fintype.card (Fin 3) = Fintype.card J := by
    have h := finrank_span_eq_card hl
    rw [hs,full,finrank_top,Module.finrank_fintype_fun_eq_card] at h
    exact h
  let e := Fintype.equivOfCardEq card
  let p := u ∘ (b ∘ e)
  let T : Three K →ₗ[K] Three K := Fintype.linearCombination K p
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


def mixed (x : Three K) : Three K := ![x 0*x 1,x 0*x 2,x 1*x 2]

def coeffMix (a b c d : Three K) : Three K :=
  ![a 0*d 1+a 1*d 0-b 0*c 1-b 1*c 0,a 0*d 2+a 2*d 0-b 0*c 2-b 2*c 0,
    a 1*d 2+a 2*d 1-b 1*c 2-b 2*c 1]

omit [Fintype I] in
theorem mixed_eval (a b c d : Three K) (h : ∀ i, a i*d i = b i*c i) (x : Three K) :
    (a ⬝ᵥ x)*(d ⬝ᵥ x) - (b ⬝ᵥ x)*(c ⬝ᵥ x) = coeffMix a b c d ⬝ᵥ mixed x := by
  simp [coeffMix,mixed,dotProduct,Fin.sum_univ_three]
  linear_combination (x 0)^2 * h 0 + (x 1)^2 * h 1 + (x 2)^2 * h 2

omit [Fintype I] in
theorem basis_zero (e : Three K ≃ₗ[K] Three K) (b : Fin 3 → I)
    (hb : ∀ i, e (Pi.single i 1) = u (b i)) (a : Three K)
    (h : ∀ i, a ⬝ᵥ u (b i) = 0) : ∀ v, a ⬝ᵥ v = 0 := by
  let l := (dotProductBilin K K a).comp e.toLinearMap
  have zero : l = 0 := by
    apply LinearMap.ext
    intro x
    rw [← show ∑ i, x i • (Pi.single i (1 : K) : Three K) = x by
      funext i; simp [Finset.sum_apply,Pi.single_apply]]
    rw [map_sum]
    apply Finset.sum_eq_zero
    intro i _
    rw [map_smul,show l (Pi.single i 1) = 0 by
      change a ⬝ᵥ e (Pi.single i 1) = 0
      rw [hb,h],smul_zero]
  intro v
  have eq : a ⬝ᵥ e (e.symm v) = 0 := DFunLike.congr_fun zero (e.symm v)
  rwa [LinearEquiv.apply_symm_apply] at eq

theorem force_mixed (e : Three K ≃ₗ[K] Three K) (f : Fin 3 → I)
    (hf : ∀ i, e (Pi.single i 1) = u (f i))
    (none : ∀ S : Set I, S.ncard ≤ 6 → ¬ detects u S) :
    ∃ a : Three K, a ≠ 0 ∧ ∀ i, a ⬝ᵥ mixed (e.symm (u i)) = 0 := by
  let p (i : I) := mixed (e.symm (u i))
  by_cases sub : Submodule.span K (Set.range p) = ⊤
  · obtain ⟨E,g,hg⟩ := basis_of_span p sub
    have cap (l : Fin 3 → I) : (Set.range l).ncard ≤ 3 := by
      have h := Set.ncard_image_le (f := l) (s := Set.univ)
      rwa [Set.image_univ,Set.ncard_univ,Nat.card_eq_fintype_card,Fintype.card_fin] at h
    have count := (Set.ncard_union_le (Set.range f) (Set.range g)).trans
      (Nat.add_le_add (cap f) (cap g))
    exfalso
    apply none _ count
    intro a b c d h x
    let pull (a : Three K) := (dotProductEquiv K (Fin 3)).symm
      ((dotProductBilin K K a).comp e.toLinearMap)
    have he (a y : Three K) : pull a ⬝ᵥ y = a ⬝ᵥ e y :=
      DFunLike.congr_fun ((dotProductEquiv K (Fin 3)).apply_symm_apply
        ((dotProductBilin K K a).comp e.toLinearMap)) y
    have diag (i) : pull a i * pull d i = pull b i * pull c i := by
      have val (v : Three K) : v ⬝ᵥ u (f i) = pull v i := by
        rw [← hf,← he,dotProduct_single,mul_one]
      simpa only [val] using h (f i) (Or.inl (Set.mem_range_self _))
    have ee (y : Three K) :
        (a ⬝ᵥ y)*(d ⬝ᵥ y)-(b ⬝ᵥ y)*(c ⬝ᵥ y) =
          coeffMix (pull a) (pull b) (pull c) (pull d) ⬝ᵥ mixed (e.symm y) := by
      rw [← mixed_eval _ _ _ _ diag,he,he,he,he,LinearEquiv.apply_symm_apply]
    apply sub_eq_zero.mp
    rw [ee]
    apply basis_zero p E g hg
    intro i
    exact (ee _).symm.trans (sub_eq_zero.mpr (h _ (Or.inr (Set.mem_range_self i))))
  obtain ⟨x,_,hx⟩ := IsConcreteLE.exists_of_lt (lt_top_iff_ne_top.mpr sub)
  obtain ⟨φ,hφ,hs⟩ := Submodule.exists_le_ker_of_notMem hx
  let a := (dotProductEquiv K (Fin 3)).symm φ
  have eq (v : Three K) : a ⬝ᵥ v = φ v :=
    DFunLike.congr_fun ((dotProductEquiv K (Fin 3)).apply_symm_apply φ) v
  refine ⟨a,fun h0 => hφ (by rw [← eq,h0,zero_dotProduct]),?_⟩
  intro i
  rw [eq]
  exact hs (Submodule.subset_span (Set.mem_range_self i))

end
end Rank39
