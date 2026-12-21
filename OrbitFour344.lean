module

public import TraceEigen344
public import Mathlib.LinearAlgebra.Dual.Lemmas

@[expose] public section

/-! Invariant subspaces of a cyclic four-space. -/
namespace Rect33.Orbit
open Module
noncomputable section
variable {K W F : Type*} [Field K] [AddCommGroup W] [Module K W] [FiniteDimensional K W]
variable [AddCommGroup F] [Module K F] [FiniteDimensional K F]

structure Cyclic (X : End K W) (b : W) : Prop where
  dim : finrank K W = 4
  gen : ∀ L : Submodule K W, (∀ x ∈ L, X x ∈ L) → b ∈ L → L = ⊤

variable {X : End K W} {b : W} (h : Cyclic X b)

def Stable (X : End K W) (L : Submodule K W) := ∀ x ∈ L, X x ∈ L

def minus (X : End K W) (c : K) := X - c • (1 : End K W)

omit [FiniteDimensional K W] in
theorem subtract (c : K) (x : W) : minus X c x = X x - c • x := rfl

omit [FiniteDimensional K W] in
theorem switch (c : K) (x : W) : X (minus X c x) = minus X c (X x) := by
  rw [subtract,subtract,map_sub,map_smul]

omit [FiniteDimensional K W] in
theorem ray_stable (c : K) : Stable X (minus X c).range := by
  rintro _ ⟨x,rfl⟩
  exact ⟨X x,(switch c x).symm⟩

include h in
theorem ray_dim (c : K) : finrank K (minus X c).ker ≤ 1 := by
  let L := (minus X c).range
  let M := L ⊔ Submodule.span K {b}
  have sub : L ≤ M := le_sup_left
  have all : M = ⊤ := by
    apply h.gen
    · intro x hx
      exact (M.sub_mem_iff_left (M.smul_mem c hx)).mp (sub ⟨x,rfl⟩)
    exact (show Submodule.span K {b} ≤ M from le_sup_right) (Submodule.mem_span_singleton_self _)
  have bound : finrank K M ≤ finrank K L + 1 := by
    by_cases hb : b ∈ L
    · have eq : M = L := sup_eq_left.mpr ((Submodule.span_singleton_le_iff_mem _ _).mpr hb)
      rw [eq];omega
    rw [show M = L ⊔ _ from rfl,Submodule.finrank_sup_span_singleton hb]
  rw [all,finrank_top] at bound
  have sz := (minus X c).finrank_range_add_finrank_ker
  unfold L at bound
  omega

theorem invariant_grow [IsAlgClosed K] (L : Submodule K W) (hl : Stable X L) (hn : L ≠ ⊤) :
    ∃ M : Submodule K W, L ≤ M ∧ Stable X M ∧ finrank K M = finrank K L + 1 := by
  let T : End K (W ⧸ L) := L.mapQ L X (show L ≤ L.comap X from hl)
  obtain ⟨u,_,hu⟩ := IsConcreteLE.exists_of_lt (lt_top_iff_ne_top.mpr hn)
  let _ : Nontrivial (W ⧸ L) := ⟨L.mkQ u,0,fun e => hu ((Submodule.Quotient.mk_eq_zero _).mp e)⟩
  obtain ⟨c,hc⟩ := T.exists_eigenvalue
  obtain ⟨v,hv⟩ := hc.exists_hasEigenvector
  obtain ⟨x,rfl⟩ := L.mkQ_surjective v
  have out : x ∉ L := fun h => hv.2 ((Submodule.Quotient.mk_eq_zero _).mpr h)
  have diff : X x - c • x ∈ L := by
    apply (Submodule.Quotient.mk_eq_zero L).mp
    change L.mkQ (X x - c • x) = 0
    rw [map_sub,map_smul,sub_eq_zero]
    exact hv.apply_eq_smul
  let M := L ⊔ Submodule.span K {x}
  have le : L ≤ M := le_sup_left
  have xm : x ∈ M := (show Submodule.span K {x} ≤ M from le_sup_right)
    (Submodule.mem_span_singleton_self _)
  refine ⟨M,le,?_,Submodule.finrank_sup_span_singleton out⟩
  change M ≤ M.comap X
  apply sup_le (show L ≤ M.comap X from fun _ hx => le (hl _ hx))
  exact (Submodule.span_singleton_le_iff_mem _ _).mpr
    ((M.sub_mem_iff_left (M.smul_mem c xm)).mp (le diff))

end
end Rect33.Orbit
#print axioms Rect33.Orbit.ray_dim
#print axioms Rect33.Orbit.invariant_grow
