module

public import JointSignal40

@[expose] public section

/-! When the two families have distinct kernel directions, the mixed row also vanishes on their span. -/
namespace Length39.Four.Relations
open Module Matrix MMRank Projection44 Rank38 Square39 Moving39 Rank344 Five39 High39
open High39.Last
noncomputable section
variable {K : Type*} [Field K]

open Length39.Four.Chart
variable {D : Type*} [AddCommGroup D] [Module K D] [FiniteDimensional K D]
variable {G : Submodule K (Rect K)}
variable {B : D →ₗ[K] P3 K →ₗ[K] Rect K}
variable {d e : D} {r s : P3 K}

namespace Signal
variable [Infinite K] (A : Signal G B)
include A

omit [FiniteDimensional K D] [Infinite K] in
theorem common_line (small : ∀ t, finrank K (B t).range ≤ 2)
    (hr : B d r = 0) (_hs : B e s = 0) (ne : B e r ≠ 0)
    (inD : B e r ∈ (B d).range) (inE : B d s ∈ (B e).range)
    (hd : 2 ≤ finrank K (B d).range) (_he : 2 ≤ finrank K (B e).range) :
    G = (B d).range ⊔ (B e).range ∧ ∃ t : K, B d s = t • B e r := by
  let M := (B d).range
  let N := (B e).range
  have sub : M ⊔ N ≤ G := sup_le (A.inside d) (A.inside e)
  have strict : M < M ⊔ N := by
    apply lt_of_le_not_ge le_sup_left
    intro back
    apply ne
    apply LinearMap.ext
    intro w
    rw [A.sym]
    exact A.kills hr _ (back (Submodule.mem_sup_right ⟨w,rfl⟩))
  have high := hd.trans_lt (Submodule.finrank_lt_finrank_of_lt strict)
  have eq := Submodule.eq_of_le_of_finrank_le sub (A.cap.trans high)
  have low : finrank K ↥(M ⊓ N : Submodule K (Rect K)) ≤ 1 :=
    (show ∀ i j a b : ℕ, 2 < i → i+j=a+b → a≤2 → b≤2 → j≤1 by omega)
      _ _ _ _ high (Submodule.finrank_sup_add_finrank_inf_eq M N) (small d) (small e)
  have le : Submodule.span K {B e r} ≤ M ⊓ N :=
    (Submodule.span_singleton_le_iff_mem _ _).mpr ⟨inD,⟨_,rfl⟩⟩
  have same := Submodule.eq_of_le_of_finrank_le le (low.trans_eq (finrank_span_singleton ne).symm)
  obtain ⟨t,ht⟩ := Submodule.mem_span_singleton.mp (same.ge ⟨⟨_,rfl⟩,inE⟩)
  exact ⟨eq.symm,t,ht.symm⟩

omit [FiniteDimensional K D] in
theorem mixed_zero [CharZero K] (small : ∀ t, finrank K (B t).range ≤ 2)
    (hr : B d r = 0) (hs : B e s = 0) (ns : B d s ≠ 0)
    (hd : 2 ≤ finrank K (B d).range) (he : 2 ≤ finrank K (B e).range)
    (t : K) (same : B d s = t • B e r) (w : D) :
    B w r r = 0 ∧ B w r s = 0 ∧ B w s s = 0 := by
  have zero {x : D} {y : P3 K} (hy : B x y = 0) (big : 2 ≤ finrank K (B x).range) :
      ∀ v, B v y y = 0 := fun v => A.kills hy _ (reach (fun c => (small c).trans big) hy v)
  have zz : B (d-t • e) (r+s) = 0 := by
    rw [map_sub,map_smul,LinearMap.sub_apply,LinearMap.smul_apply,map_add,map_add,hr,hs,same,
      zero_add,add_zero,sub_self]
  have hi : 2 ≤ finrank K (B (d-t • e)).range := by
    apply A.grows (r:=s)
    · rw [map_sub,map_smul,LinearMap.sub_apply,LinearMap.smul_apply,hs,smul_zero,sub_zero]
      exact ns
    rw [map_sub,map_smul,LinearMap.sub_apply,LinearMap.smul_apply,hs,smul_zero,sub_zero]
    exact zero hs he d
  have cross := zero zz hi w
  rw [map_add (B w),LinearMap.add_apply,map_add,map_add,zero hr hd,zero hs he,
    A.sym w s r,zero_add,add_zero,← two_smul K] at cross
  exact ⟨zero hr hd _,(smul_eq_zero.mp cross).resolve_left two_ne_zero,zero hs he _⟩

end Signal

end
end Length39.Four.Relations
