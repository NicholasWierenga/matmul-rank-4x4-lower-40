module

public import Quadratic
public import Mathlib.LinearAlgebra.Matrix.Dual

@[expose] public section

/-! Any two nonzero full multiplier words have intersecting supports.
Otherwise the products with the twelve-dimensional second space would
require 24 dimensions outside the sixteen-dimensional test space.
This suffices to select the six points for the quadratic calculation. -/
namespace Projection44
open MMRank Module Matrix
noncomputable section

variable {K I : Type*} [Field K] [Fintype I]
variable (a : Square K I) (η : V K)

theorem meet (hη : η ≠ 0)
    (nz : ∀ m ∈ Rank344.M a η, ∀ y ∈ B0 a η, m*y = 0 → m = 0 ∨ y = 0)
    (hr : Fintype.card I ≤ 39)
    (m n : I → K) (hm : m ∈ Rank344.M a η) (hn : n ∈ Rank344.M a η)
    (hm0 : m ≠ 0) (hn0 : n ≠ 0) : ∃ i, m i ≠ 0 ∧ n i ≠ 0 := by
  by_contra h
  let B := B0 a η
  let f : (B × B) →ₗ[K] (I → K) :=
    ((LinearMap.mulLeft K m).comp (B.subtype.comp (LinearMap.fst K _ _))) +
    ((LinearMap.mulLeft K n).comp (B.subtype.comp (LinearMap.snd K _ _)))
  have inj : Function.Injective f := by
    apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    rintro ⟨b,c⟩ he
    change m*b.val + n*c.val = 0 at he
    have hmb : m*b.val = 0 := by
      funext i
      by_cases h0 : m i = 0
      · simp [h0]
      have hv : n i = 0 := by_contra (fun hx => h ⟨i,h0,hx⟩)
      simpa [hv] using congrFun he i
    rw [hmb,zero_add] at he
    exact Prod.ext (Subtype.ext ((nz m hm _ b.property hmb).resolve_left hm0))
      (Subtype.ext ((nz n hn _ c.property he).resolve_left hn0))
  have sub : f.range ≤ coordinateOrthogonal a.toCoefficients.gamma.range := by
    rintro _ ⟨⟨b,c⟩,rfl⟩
    apply a.restricted_product_le_orthogonal (coordinateHyperplane η)
    exact Submodule.add_mem _ (Submodule.mul_mem_mul hm b.property)
      (Submodule.mul_mem_mul hn c.property)
  have hdim : finrank K B = 12 := by
    have hf : finrank K (coordinateHyperplane η) = 3 := by
      have h := hyper_dim η hη
      omega
    rw [show B = B0 a η from rfl,B0,a.finrank_betaInto,Fintype.card_fin,hf]
  have le := Submodule.finrank_mono sub
  rw [LinearMap.finrank_range_of_inj inj,Module.finrank_prod,hdim,finrank_coordinateOrthogonal,
    a.finrank_range_gamma,Fintype.card_fin] at le
  omega

abbrev pts (i : I) := a.U i *ᵥ η

theorem full_eval (hη : η ≠ 0) (φ : V K →ₗ[K] K) (hφ : φ ≠ 0) :
    (φ ∘ pts a η) ∈ Rank344.M a η ∧ (φ ∘ pts a η) ≠ 0 := by
  obtain ⟨v,rfl⟩ := (dotProductEquiv K (Fin 4)).surjective φ
  have he : (dotProductEquiv K (Fin 4) v ∘ pts a η) =
      a.toCoefficients.alpha (hyperplaneInput η v).val :=
    funext (fun i => (a.toCoefficients.alpha_hyperplaneInput_apply η v i).symm)
  rw [he]
  refine ⟨⟨_,(hyperplaneInput η v).property,rfl⟩,?_⟩
  intro h
  have hz : vecMulVec η v = 0 := a.alpha_injective (h.trans (map_zero _).symm)
  have hv := ((outerProduct_eq_zero_iff _ _).mp hz).resolve_left hη
  exact hφ (by rw [hv,map_zero])

theorem point_basis (hη : η ≠ 0) :
    ∃ e : V K ≃ₗ[K] V K, ∃ b : Fin 4 → I, ∀ i, e (Pi.single i 1) = pts a η (b i) := by
  classical
  have full : Submodule.span K (Set.range (pts a η)) = ⊤ := by
    by_contra h
    obtain ⟨v,_,hv⟩ := IsConcreteLE.exists_of_lt (lt_top_iff_ne_top.mpr h)
    obtain ⟨φ,hφ,hs⟩ := Submodule.exists_le_ker_of_notMem hv
    have nz : φ ≠ 0 := fun he => hφ (by rw [he]; rfl)
    apply (full_eval a η hη φ nz).2
    funext i
    exact hs (Submodule.subset_span (Set.mem_range_self i))
  obtain ⟨J,b,hi,hs,hl⟩ := exists_linearIndependent' K (pts a η)
  let : Finite J := Finite.of_injective b hi
  let : Fintype J := Fintype.ofFinite J
  have card : Fintype.card (Fin 4) = Fintype.card J := by
    have h := finrank_span_eq_card hl
    rw [hs,full,finrank_top,Module.finrank_fintype_fun_eq_card] at h
    exact h
  let e := Fintype.equivOfCardEq card
  let p := pts a η ∘ (b ∘ e)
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

theorem choose_witness (hη : η ≠ 0)
    (nz : ∀ m ∈ Rank344.M a η, ∀ y ∈ B0 a η, m*y = 0 → m = 0 ∨ y = 0)
    (hr : Fintype.card I ≤ 39) (e : V K ≃ₗ[K] V K) :
    ∃ i j, witness (e.symm (pts a η i)) (e.symm (pts a η j)) := by
  classical
  let u : Fin 4 → V K →ₗ[K] K := fun k => (LinearMap.proj k).comp e.symm.toLinearMap
  have ev (k : Fin 4) (x : V K) : u k (e x) = x k := by simp [u]
  have h0 (k : Fin 4) : u k ≠ 0 := by
    intro h
    have := ev k (Pi.single k 1)
    simp [h] at this
  have full k := full_eval a η hη (u k) (h0 k)
  obtain ⟨i,hi,hi'⟩ := meet a η hη nz hr _ _ (full 0).1 (full 1).1 (full 0).2 (full 1).2
  let x := e.symm (pts a η i)
  let v := x 1 • u 2 - x 2 • u 1
  have hv : v ≠ 0 := by
    intro he
    have h := DFunLike.congr_fun he (e (Pi.single 2 1))
    apply hi'
    change x 1 = 0
    simpa [v,ev,Pi.single_apply] using h
  have hfull := full_eval a η hη v hv
  obtain ⟨j,hj,hj'⟩ := meet a η hη nz hr _ _ (full 0).1 hfull.1 (full 0).2 hfull.2
  exact ⟨i,j,hi,hj,hj'⟩

end
end Projection44
