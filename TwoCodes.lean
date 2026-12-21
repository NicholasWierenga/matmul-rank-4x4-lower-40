module

public import ConicMotion

@[expose] public section

/-! Compare two distinct weighted evaluations containing the same
eight-dimensional subspace with pairwise independent evaluations. -/
namespace Rank39
open Matrix Module Projection44 MMRank
noncomputable section
variable {K I : Type*} [Field K] [Fintype I]

open Polynomial

variable (t s : I → K) (m n : I → K) (D : Submodule K (I → K))

def values : K[X] →ₗ[K] (I → K) :=
  LinearMap.pi fun i => m i • sample (t i)

def carries : Prop := ∀ x ∈ D, ∃ f ∈ degreeLT K 12, values t m f = x

def distinguishes : Prop := ∀ i j, i ≠ j → ∃ x ∈ D, x i = 0 ∧ x j ≠ 0

abbrev repSpace := degreeLT K 12 ⊓ D.comap (values t m)

omit [Fintype I] in
theorem read_value (f : K[X]) (i : I) : values t m f i = m i * f.eval (t i) := rfl

omit [Fintype I] in
theorem rep_size (h : carries t m D) (hd : 8 ≤ finrank K D) :
    8 ≤ finrank K (repSpace t m D) := by
  let H := repSpace t m D
  let _ : FiniteDimensional K H := Module.Finite.of_injective
    (Submodule.inclusion (show H ≤ degreeLT K 12 from inf_le_left))
      (Submodule.inclusion_injective _)
  have eq : H.map (values t m) = D := by
    ext x
    constructor
    · rintro ⟨f,hf,rfl⟩
      exact hf.2
    · intro hx
      obtain ⟨f,hf,rfl⟩ := h _ hx
      exact ⟨f,⟨hf,hx⟩,rfl⟩
  rw [← eq] at hd
  exact hd.trans (Submodule.finrank_map_le _ H)

theorem common_of_codes (hr : Fintype.card I = 31) (ht : Function.Injective t)
    (hs : Function.Injective s) (hm : ∀ i, m i ≠ 0) (hn : ∀ i, n i ≠ 0)
    (d : 8 ≤ finrank K D) (sep : distinguishes D) (h : carries t m D) (g : carries s n D) :
    Common t s (m/n) (repSpace t m D) := by
  refine ⟨ht,hs,hr,inf_le_left,rep_size t m D h d,fun i => div_ne_zero (hm i) (hn i),?_,?_⟩
  · intro f hf
    obtain ⟨p,hp,e⟩ := g (values t m f) hf.2
    refine ⟨p,Nat.le_of_lt_succ (polynomial_lt (by decide) hp),?_⟩
    intro i
    have y := congrFun e i
    rw [read_value,read_value] at y
    apply mul_left_cancel₀ (hn i)
    rw [y,Pi.div_apply,← mul_assoc,mul_div_cancel₀ _ (hn i)]
  · intro i j hij
    obtain ⟨x,hx,hi,hj⟩ := sep i j hij
    obtain ⟨f,hf,rfl⟩ := h _ hx
    exact ⟨f,⟨hf,hx⟩,(mul_eq_zero.mp (show m i * f.eval (t i) = 0 from hi)).resolve_left (hm i),
      fun e => hj (by rw [read_value,e,mul_zero])⟩

theorem relations_of_codes (hr : Fintype.card I = 31) (ht : Function.Injective t)
    (hs : Function.Injective s) (hm : ∀ i, m i ≠ 0) (hn : ∀ i, n i ≠ 0)
    (d : 8 ≤ finrank K D) (sep : distinguishes D) (h : carries t m D) (g : carries s n D)
    (u v : I → Three K) (hu : onConic u s) (hv : onConic v t) :
    ∃ S : Set I, 27 ≤ S.ncard ∧ relates u v S := by
  have c := common_of_codes t s m n D hr ht hs hm hn d sep h g
  have b := common_of_codes s t n m D hr hs ht hn hm d sep g h
  exact compare_conics t s _ _ c (common_samples _ _ _ _ b) _ _ hu hv

end
end Rank39
