module

public import Mark344
public import EigenRange344

@[expose] public section

/-! A line of the first plane carrying a square restriction of
the response contributes the size of the pencil in simple drops. -/
namespace Rect33.Five
open Matrix Module MMRank Projection44 Rank344 Rank39
noncomputable section
open scoped Classical
variable {K Y : Type*} [Field K] [AddCommGroup Y] [Module K Y] [FiniteDimensional K Y]

theorem parallel (x y : Three K) (xn : x ≠ 0) (mem : x ∈ Submodule.span K {y}) :
    y ∈ Submodule.span K {x} := by
  obtain ⟨c,hc⟩ := Submodule.mem_span_singleton.mp mem
  have cn : c ≠ 0 := fun e => xn (by rw [← hc,e,zero_smul])
  exact Submodule.mem_span_singleton.mpr ⟨c⁻¹,by rw [← hc,inv_smul_smul₀ cn]⟩

variable (u w : Three K) (un : u ≠ 0) (out : w ∉ Submodule.span K {u})
include un out

theorem pencil_point (t : K) :
    u - t • w ≠ 0 ∧ w ∉ Submodule.span K {u - t • w} := by
  have h : u ∉ Submodule.span K {w} := fun m => out (parallel u w un m)
  constructor
  · intro e
    exact h (Submodule.mem_span_singleton.mpr ⟨t,(sub_eq_zero.mp e).symm⟩)
  intro e
  have wn : w ≠ 0 := fun z => out (by rw [z];exact Submodule.zero_mem _)
  have m := parallel w _ wn e
  have hh := (Submodule.span K {w}).add_mem m
    ((Submodule.span K {w}).smul_mem t (Submodule.mem_span_singleton_self _))
  exact h (by simpa using hh)

theorem pencil_distinct (t r : K) (he : u - t • w ∈ Submodule.span K {u - r • w}) : t = r := by
  by_contra h
  apply (pencil_point u w un out r).2
  apply (Submodule.smul_mem_iff _ (sub_ne_zero.mpr h)).mp
  have z := (Submodule.span K {u - r • w}).sub_mem (Submodule.mem_span_singleton_self _) he
  rwa [sub_sub_sub_cancel_left,← sub_smul] at z

variable (B : Response K Y) (X : Submodule K (V K)) (H : Submodule K Y)
    (du : ∀ x ∈ X, B u x ∈ H) (dw : ∀ x ∈ X, B w x ∈ H)
    (d : finrank K X = finrank K H) (inj : Function.Injective (B w))
    (reg : Regular B)

include du dw d inj reg in
theorem pencil_drops [IsAlgClosed K] :
    ∃ S : Finset K, S.card = finrank K X ∧ ∀ t ∈ S, Drop B (u - t • w) := by
  let A := (B u).domRestrict X
  let C := (B w).domRestrict X
  let A' := A.codRestrict H (fun x => du _ x.property)
  let C' := C.codRestrict H (fun x => dw _ x.property)
  have ci : Function.Injective C' := by
    intro x y h
    exact Subtype.ext (inj (congrArg Subtype.val h))
  let e := LinearEquiv.ofBijective C' ⟨ci,
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank d).mp ci⟩
  let F : Module.End K X := e.symm.toLinearMap.comp A'
  have eq (x : X) (t : K) :
      B w ((F - t • LinearMap.id : Module.End K X) x).val = B (u - t • w) x.val := by
    have y : B w (F x).val = B u x.val :=
      congrArg Subtype.val (e.apply_symm_apply (A' x))
    change B w ((F x).val - t • x.val) = _
    rw [map_sub,map_smul,y,map_sub,map_smul,LinearMap.sub_apply,LinearMap.smul_apply]
  have sm (t : K) : finrank K (F - t • LinearMap.id).ker ≤ 1 := by
    have sub : (F - t • LinearMap.id).ker.map X.subtype ≤ (B (u - t • w)).ker := by
      rintro _ ⟨x,hx,rfl⟩
      apply LinearMap.mem_ker.mpr
      change B (u - t • w) x.val = 0
      rw [← eq,LinearMap.mem_ker.mp hx,Submodule.coe_zero,map_zero]
    have h := (Submodule.finrank_mono sub).trans (reg.cap _ (pencil_point u w un out t).1)
    rwa [Submodule.finrank_map_subtype_eq] at h
  have root (x : X) (t : K) (h : F x = t • x) : B (u - t • w) x.val = 0 := by
    have zero : (F - t • LinearMap.id : Module.End K X) x = 0 := sub_eq_zero.mpr h
    rw [← eq,zero,Submodule.coe_zero,map_zero]
  have sep (t : K) (x : X) (xn : x ≠ 0) (h : F x = t • x) :
      x ∉ (F - t • LinearMap.id).range := by
    obtain ⟨ne,ind⟩ := pencil_point u w un out t
    have no := transverse reg ne (show x.val ≠ 0 from fun e => xn (Subtype.ext e))
      (root x t h) w ind
    rintro ⟨y,hy⟩
    apply no
    exact ⟨y.val,(eq y t).symm.trans (by rw [hy])⟩
  obtain ⟨S,dS,good⟩ := simple_eigenvalues F sm sep (finrank K X) ⊤
    (fun _ _ => Submodule.mem_top) (by rw [finrank_top])
  refine ⟨S,dS,?_⟩
  intro t ht
  obtain ⟨x,_,xn,hx⟩ := good t ht
  exact ⟨(pencil_point u w un out t).1,x.val,fun e => xn (Subtype.ext e),root x t hx⟩

end
end Rect33.Five

#print axioms Rect33.Five.pencil_drops

