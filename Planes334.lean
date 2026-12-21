module

public import Fixed334

@[expose] public section

/-! In an injection pencil, any four distinct image hyperplanes have
zero intersection. This replaces a polynomial normal form. -/
namespace Rank334
open MMRank Matrix Module Rank344
noncomputable section
variable {K : Type*} [Field K]

structure PencilSpace (K : Type*) [Field K] where
  space : Submodule K (Col K)
  dim : finrank K space = 2
  inj : ∀ D ∈ space, D ≠ 0 → Function.Injective D

namespace PencilSpace
variable (L : PencilSpace K)

theorem choose_pair : ∃ D ∈ L.space, D ≠ 0 ∧ ∃ E ∈ L.space, E ∉ Submodule.span K {D} := by
  have ne : L.space ≠ ⊥ := Submodule.one_le_finrank_iff.mp (by rw [L.dim];omega)
  obtain ⟨D,hD,dn⟩ := L.space.ne_bot_iff.mp ne
  have out : ¬ L.space ≤ Submodule.span K {D} := by
    intro h
    have hi := Submodule.finrank_mono h
    rw [L.dim,finrank_span_singleton dn] at hi
    omega
  obtain ⟨E,hE,en⟩ := Set.not_subset.mp out
  exact ⟨D,hD,dn,E,hE,en⟩

theorem total (D E : Col K) (hd : D ∈ L.space) (dn : D ≠ 0) (he : E ∈ L.space)
    (en : E ∉ Submodule.span K {D}) :
    Submodule.span K {D} ⊔ Submodule.span K {E} = L.space := by
  apply Submodule.eq_of_le_of_finrank_le
    (sup_le ((Submodule.span_singleton_le_iff_mem _ _).mpr hd)
      ((Submodule.span_singleton_le_iff_mem _ _).mpr he))
  rw [L.dim,Submodule.finrank_sup_span_singleton en,finrank_span_singleton dn]

theorem no_stable [IsAlgClosed K] (Y : Submodule K (S K)) (yn : Y ≠ ⊥)
    (D : Col K) (hd : D ∈ L.space) (dn : D ≠ 0) (h : Y ≤ D.range)
    (stable : ∀ x, D x ∈ Y → ∀ F ∈ L.space, F x ∈ Y) : False := by
  let _ : AddCommGroup L.space :=
    Submodule.addCommGroup (R := K) (M := Col K) _
  let _ : Nontrivial Y := Submodule.nontrivial_iff_ne_bot.mpr yn
  obtain ⟨R,hr⟩ := D.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr (L.inj D hd dn))
  have eq (y : Y) : D (R y.val) = y.val := by
    obtain ⟨x,hx⟩ := h y.property
    rw [← hx,show R (D x) = x from LinearMap.congr_fun hr x]
  let B : L.space →ₗ[K] Y →ₗ[K] Y := {
    toFun F := ((F.val.comp R).domRestrict Y).codRestrict Y (fun y =>
      stable (R y.val) (by rw [eq]; exact y.property) F.val F.property)
    map_add' := by intros; apply LinearMap.ext; intro; apply Subtype.ext; rfl
    map_smul' := by intros; apply LinearMap.ext; intro; apply Subtype.ext; rfl }
  have hi : finrank K L.space ≤ 1 := by
    apply finrank_right_le_one_of_nonsingular_bilinear rfl B.flip
    intro y F e
    by_cases fz : F.val = 0
    · exact Or.inr (Subtype.ext fz)
    have r : R y.val = 0 := (L.inj _ F.property fz)
      ((show F.val (R y.val) = 0 from congrArg Subtype.val e).trans (map_zero _).symm)
    exact Or.inl (Subtype.ext ((eq y).symm.trans (by rw [r,map_zero];rfl)))
  rw [L.dim] at hi
  omega

variable (D E : Col K) (hd : D ∈ L.space) (dn : D ≠ 0) (he : E ∈ L.space)
    (en : E ∉ Submodule.span K {D})

def atPoint (c : K) : Col K := E + c • D

include hd he in
theorem at_mem (c : K) : atPoint D E c ∈ L.space := L.space.add_mem he (L.space.smul_mem _ hd)

include en in
theorem at_ne (c : K) : atPoint D E c ≠ 0 := by
  intro h
  apply en
  exact Submodule.mem_span_singleton.mpr ⟨-c,by rw [neg_smul];exact (eq_neg_of_add_eq_zero_left h).symm⟩

include hd dn he en in
theorem at_span (c d : K) (ne : c ≠ d) :
    Submodule.span K {atPoint D E c} ⊔ Submodule.span K {atPoint D E d} = L.space := by
  apply L.total _ _ (L.at_mem D E hd he c) (at_ne D E en c) (L.at_mem D E hd he d)
  intro h
  obtain ⟨r,hr⟩ := Submodule.mem_span_singleton.mp h
  have e : (r-1) • E = (d-r*c) • D := by
    apply LinearMap.ext
    intro x
    funext j
    have h := congrFun (DFunLike.congr_fun hr x) j
    simp only [atPoint,LinearMap.smul_apply,LinearMap.add_apply,Pi.add_apply,Pi.smul_apply,smul_eq_mul] at h ⊢
    linear_combination h
  have r1 : r = 1 := by
    by_contra n
    apply en
    apply (Submodule.smul_mem_iff _ (sub_ne_zero.mpr n)).mp
    rw [e]
    exact Submodule.mem_span_singleton.mpr ⟨_,rfl⟩
  rw [r1,one_smul] at hr
  exact ne ((smul_left_injective K dn) (add_left_cancel hr))

end PencilSpace
end
end Rank334

#print axioms Rank334.PencilSpace.no_stable
