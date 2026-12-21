module

public import PairGrowth

@[expose] public section

/-! In the dimension-eleven defect image, the exceptional
three-dimensional value spaces coincide. -/
namespace Moving39
open Module MMRank Matrix Projection44
noncomputable section
variable {K X Y : Type*} [Field K] [AddCommGroup X] [Module K X] [FiniteDimensional K X]
  [AddCommGroup Y] [Module K Y]
variable {Q : X →ₗ[K] V K →ₗ[K] Y} {v : V K} {S : Set (V K)}

namespace SliceData
variable (A : SliceData Q v S)
include A

variable [Infinite K]

theorem simultaneous (u : V K) (h : V K) (hh : h ∈ S) (hu : h ⬝ᵥ u ≠ 0)
    (f : V K) (hf : f ∈ S) :
    values Q v f ≤ (generated Q S).map (Q.flip u) := by
  let L := ((generated Q S).map (Q.flip u)).comap (Q.flip v)
  have good (g : V K) (hg : g ∈ S) (gu : g ⬝ᵥ u ≠ 0) : fibre Q g ≤ L := by
    intro x hx
    change Q x v ∈ (generated Q S).map (Q.flip u)
    rw [fibre_value Q g x hx u gu v]
    exact Submodule.smul_mem _ _ ⟨x,fibre_in _ _ hg hx,rfl⟩
  have sub : fibre Q f ≤ L := by
    by_cases fn : f ⬝ᵥ u = 0
    · apply A.specialize f hf h hh
      intro t tn ht
      apply good _ ht
      rw [add_dotProduct,smul_dotProduct,fn,zero_add]
      exact smul_ne_zero tn hu
    exact good f hf fn
  rintro _ ⟨x,hx,rfl⟩
  exact sub hx

theorem all_in (u : V K) (h : V K) (hh : h ∈ S) (hu : h ⬝ᵥ u ≠ 0)
    (w : V K) :
    generated Q S ≤ ((generated Q S).map (Q.flip u)).comap (Q.flip w) := by
  apply iSup_le
  intro f x hx
  change Q x w ∈ (generated Q S).map (Q.flip u)
  rw [fibre_value Q f.val x hx v (A.good _ f.property) w]
  exact Submodule.smul_mem _ _ (A.simultaneous u h hh hu _ f.property ⟨x,hx,rfl⟩)

theorem constant (f : V K) (hf : f ∈ S) (g : V K) (hg : g ∈ S) :
    values Q v f = values Q v g := by
  classical
  by_contra ne
  have lo : finrank K (Submodule.span K {f,g}) ≤ 2 := by
    have hi := finrank_span_le_card (R:=K) ({f,g} : Set (V K))
    rw [Set.toFinset_card,Set.fintypeCard_eq_ncard] at hi
    have e := hi.trans (Set.ncard_insert_le f {g})
    rw [Set.ncard_singleton] at e
    exact e
  obtain ⟨h,hh,hn⟩ := A.wide _ lo
  obtain ⟨u,hu,out⟩ := separate_row _ h hn
  have lower := A.pair_extra f hf g hg ne u (out _ (Submodule.subset_span (by simp)))
    (out _ (Submodule.subset_span (by simp)))
  let H := generated Q S
  let T := (Q.flip u).domRestrict H
  let W := H.map (Q.flip u)
  have high : 4 ≤ finrank K W := by
    by_contra! low
    have le : finrank K W ≤ 3 := by omega
    have e := Submodule.eq_of_le_of_finrank_le (A.simultaneous u h hh hu f hf)
      (le.trans_eq (A.values_dim _ hf).symm)
    have d := Submodule.eq_of_le_of_finrank_le (A.simultaneous u h hh hu g hg)
      (le.trans_eq (A.values_dim _ hg).symm)
    exact ne (e.trans d.symm)
  have eq : T.ker.map H.subtype = H ⊓ (Q.flip u).ker := by
    ext x
    constructor
    · rintro ⟨z,hz,rfl⟩
      exact ⟨z.property,hz⟩
    · rintro ⟨hx,hk⟩
      exact ⟨⟨x,hx⟩,hk,rfl⟩
  have kt : 8 ≤ finrank K T.ker := by
    rw [← Submodule.finrank_map_subtype_eq H T.ker,eq]
    exact lower
  have d : finrank K W + finrank K T.ker = finrank K H := by
    unfold W
    rw [← LinearMap.range_domRestrict]
    exact T.finrank_range_add_finrank_ker
  have highH := H.finrank_le
  rw [A.source] at highH
  have top : H = ⊤ := Submodule.eq_top_of_finrank_eq (by rw [A.source];omega)
  have req : 5 ≤ finrank K W := by
    apply A.target
    intro w
    rintro _ ⟨x,rfl⟩
    exact A.all_in u h hh hu w (show x ∈ H by rw [top];trivial)
  omega

end SliceData
end
end Moving39
