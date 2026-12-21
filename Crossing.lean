module

public import Incidence

@[expose] public section

/-! In a three-dimensional row space any two rank-one maps share
a nonzero kernel vector. There are no triple incidences. -/
namespace Rank38
open MMRank Module Projection44 Rank344
noncomputable section
variable {K X U S F Z : Type*} [Field K]
  [AddCommGroup X] [Module K X] [FiniteDimensional K X]
  [AddCommGroup U] [Module K U] [FiniteDimensional K U]
  [AddCommGroup S] [Module K S] [FiniteDimensional K S]
  [AddCommGroup F] [Module K F] [AddCommGroup Z] [Module K Z]

variable {B : Z →ₗ[K] U →ₗ[K] S →ₗ[K] F} {M : U →ₗ[K] X →ₗ[K] S}
variable (m : Model B M) (d : Directions B M)
include m d


theorem crossing (i j : ℕ) (he : i ≠ j) :
    ∃ w : U, w ≠ 0 ∧ M w (d.x i) = 0 ∧ M w (d.x j) = 0 ∧
      (M w).ker = pairSpan d i j ∧ ∀ k, k ≠ i → k ≠ j → M w (d.x k) ≠ 0 := by
  let C := M.flip (d.x i)
  let D := M.flip (d.x j)
  have two (k : ℕ) : finrank K (M.flip (d.x k)).ker = 2 := by
    have h := (M.flip (d.x k)).finrank_range_add_finrank_ker
    rw [image_line m d k,m.ud] at h
    omega
  have hn : C.ker ⊓ D.ker ≠ ⊥ := by
    intro e
    have h := Submodule.finrank_sup_add_finrank_inf_eq C.ker D.ker
    have hle := (C.ker ⊔ D.ker).finrank_le
    rw [e,finrank_bot,show finrank K C.ker = 2 from two i,show finrank K D.ker = 2 from two j] at h
    rw [m.ud] at hle
    omega
  obtain ⟨w,hw,hw0⟩ := (Submodule.ne_bot_iff _).mp hn
  have sub : pairSpan d i j ≤ (M w).ker :=
    sup_le ((Submodule.span_singleton_le_iff_mem _ _).mpr hw.1)
      ((Submodule.span_singleton_le_iff_mem _ _).mpr hw.2)
  have eq : (M w).ker = pairSpan d i j :=
    (Submodule.eq_of_le_of_finrank_le sub ((m.bound w hw0).trans_eq (pair_dimension d i j he).symm)).symm
  exact ⟨w,hw0,hw.1,hw.2,eq,fun k hi hj hz =>
    outside_pair_span m d i j k he hi hj (eq.le (LinearMap.mem_ker.mpr hz))⟩

theorem independent_three_images (i j k : ℕ) (he : i ≠ j) (hi : k ≠ i) (hj : k ≠ j)
    (w : U) (h1 : M w (d.x i) ≠ 0) (h2 : M w (d.x j) ≠ 0) (h3 : M w (d.x k) ≠ 0)
    (S' : Submodule K S) (m1 : M w (d.x i) ∈ S') (m2 : M w (d.x j) ∈ S')
    (m3 : M w (d.x k) ∈ S') : 3 ≤ finrank K S' := by
  let L := Submodule.span K {M w (d.x i)}
  let N := L ⊔ Submodule.span K {M w (d.x j)}
  have out : M w (d.x j) ∉ L := by
    rw [show L = _ from image_single m d i w h1]
    exact separate m d j i he.symm w h2
  have two : finrank K N = 2 := by
    rw [show N = L ⊔ _ from rfl,Submodule.finrank_sup_span_singleton out,
      show finrank K L = 1 from finrank_span_singleton h1]
  have out' : M w (d.x k) ∉ N := by
    intro hz
    obtain ⟨v,_,vi,vj,_,vt⟩ := crossing m d i j he
    have sub : N ≤ blocked B v := by
      unfold N L
      rw [image_single m d i w h1,image_single m d j w h2]
      exact sup_le (range_blocked (m.joint _) vi) (range_blocked (m.joint _) vj)
    have hline : (M.flip (d.x k)).range ≤ blocked B v :=
      (image_single m d k w h3).symm.le.trans ((Submodule.span_singleton_le_iff_mem _ _).mpr (sub hz))
    exact live m d k v (vt k hi hj) (hline ⟨v,rfl⟩)
  have sub : N ⊔ Submodule.span K {M w (d.x k)} ≤ S' :=
    sup_le (sup_le ((Submodule.span_singleton_le_iff_mem _ _).mpr m1)
      ((Submodule.span_singleton_le_iff_mem _ _).mpr m2)) ((Submodule.span_singleton_le_iff_mem _ _).mpr m3)
  have h := Submodule.finrank_mono sub
  rwa [Submodule.finrank_sup_span_singleton out',two] at h

end
end Rank38
