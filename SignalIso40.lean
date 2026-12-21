module

public import CommonSignal40

@[expose] public section

/-! A nonsingular symmetric family exists, and its rows span the three-dimensional space of symmetrizers. -/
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
variable [CharZero K] [Infinite K] (A : Signal G B)
include A

omit [FiniteDimensional K D] in
theorem invertible : ∃ d, Function.Injective (B d) := by
  by_contra! none
  have small (t : D) : finrank K (B t).range ≤ 2 := by
    have d := (B t).finrank_range_add_finrank_ker
    rw [show finrank K (P3 K) = 3 by simp [P3]] at d
    have k := Submodule.one_le_finrank_iff.mpr (mt LinearMap.ker_eq_bot.mp (none t))
    omega
  obtain ⟨d,e,r,s,rn,sn,hr,hs,ne,ns,inD,inE,hd,he⟩ := A.joint small
  obtain ⟨all,t,eq⟩ := A.common_line small hr hs ne inD inE hd he
  let X := Submodule.span K {r} ⊔ Submodule.span K {s}
  have out : s ∉ Submodule.span K {r} := by
    intro h
    obtain ⟨a,h⟩ := Submodule.mem_span_singleton.mp h
    exact ns (by rw [← h,map_smul,hr,smul_zero])
  have dx : finrank K X = 2 := by
    unfold X
    rw [Submodule.finrank_sup_span_singleton out,finrank_span_singleton rn]
  have split (x : P3 K) (hx : x ∈ X) : ∃ a b : K, x = a • r+b • s := by
    obtain ⟨p,hp,q,hq,h⟩ := Submodule.mem_sup.mp hx
    obtain ⟨a,rfl⟩ := Submodule.mem_span_singleton.mp hp
    obtain ⟨b,rfl⟩ := Submodule.mem_span_singleton.mp hq
    exact ⟨a,b,h.symm⟩
  let C := B e r
  have zs : C s = 0 := A.kills hs C ⟨r,rfl⟩
  have zr : C r = 0 := A.kills hr C inD
  have cap : finrank K C.range ≤ 1 := by
    have sub : X ≤ C.ker := sup_le
      ((Submodule.span_singleton_le_iff_mem _ _).mpr (show r ∈ C.ker from zr))
      ((Submodule.span_singleton_le_iff_mem _ _).mpr (show s ∈ C.ker from zs))
    have hi := dx.ge.trans (Submodule.finrank_mono sub)
    have d := C.finrank_range_add_finrank_ker
    rw [show finrank K (P3 K) = 3 by simp [P3]] at d
    omega
  apply A.cost X X C.range (by rw [dx]) cap
  · intro w x hx y hy
    obtain ⟨a,b,rfl⟩ := split x hx
    obtain ⟨c,d',rfl⟩ := split y hy
    obtain ⟨rr,rs,ss⟩ := A.mixed_zero small hr hs ns hd he t eq w
    simp only [map_add,map_smul,LinearMap.add_apply,LinearMap.smul_apply,rr,rs,ss,
      A.sym w s r,zero_add,smul_zero]
  intro F hF x hx
  obtain ⟨a,b,rfl⟩ := split x hx
  obtain ⟨_,⟨u,rfl⟩,_,⟨v,rfl⟩,rfl⟩ := Submodule.mem_sup.mp (all.le hF)
  rw [map_add,map_smul,map_smul,LinearMap.add_apply,LinearMap.add_apply,A.sym d u r,A.sym e v r,
    A.sym d u s,A.sym e v s,hr,hs,LinearMap.zero_apply,LinearMap.zero_apply,zero_add,add_zero,eq,
    LinearMap.smul_apply]
  exact C.range.add_mem (C.range.smul_mem _ ⟨v,rfl⟩)
    (C.range.smul_mem _ (C.range.smul_mem _ ⟨u,rfl⟩))

omit [CharZero K] [Infinite K] [FiniteDimensional K D] in
theorem full (inj : Function.Injective (B d)) : (B d).range = G :=
  Submodule.eq_of_le_of_finrank_le (A.inside d)
    (by rw [LinearMap.finrank_range_of_inj inj];exact A.cap.trans_eq (by simp [P3]))

end Signal

end
end Length39.Four.Relations
