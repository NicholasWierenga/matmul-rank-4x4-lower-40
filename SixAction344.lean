module

public import SixIso344
public import NoFlat344

@[expose] public section

/-! Evaluations as endomorphisms of the physical row space. -/
namespace Rect33.Low.Six
open Matrix Module MMRank Projection44 Rank344 Rank39 Rank38 Square39
noncomputable section
open scoped Classical
variable {K I : Type*} [Field K] [Fintype I]

variable {a : Rect K I} {η : V K}

local instance : AddCommGroup (planeValues a η) :=
  Submodule.addCommGroup (R:=K) (M:=FullOutput a η) _
local instance : AddCommGroup (Rank344.H a η) :=
  Submodule.addCommGroup (R:=K) (M:=Three K →ₗ[K] V K) _


structure Model (a : Rect K I) (η : V K) where
  frame : Frame a η
  e : Three K
  good : goodAt (B a η) e
  bij : Function.Bijective (evalH a η e)

theorem model [IsAlgClosed K] (r : Frame a η) : Nonempty (Model a η) := by
  obtain ⟨e,good,bij⟩ := iso r
  exact ⟨r,e,good,bij⟩

namespace Model
variable (m : Model a η)

def atBase : Rank344.H a η ≃ₗ[K] V K := LinearEquiv.ofBijective (evalH a η m.e) m.bij

def action : Three K →ₗ[K] End K (V K) :=
  ((Rank344.H a η).subtype.comp m.atBase.symm.toLinearMap).flip

theorem one : m.action m.e = 1 := by
  apply LinearMap.ext
  intro x
  exact m.atBase.apply_symm_apply x

theorem act (u : Three K) (C : Three K →ₗ[K] V K) (hc : C ∈ Rank344.H a η) :
    m.action u (C m.e) = C u := by
  have h := m.atBase.symm_apply_apply ⟨C,hc⟩
  exact DFunLike.congr_fun (congrArg Subtype.val h) u

theorem paired (u v : Three K) (x : V K) :
    normalizedRead a η u (m.action v x) = normalizedRead a η v (m.action u x) := by
  let C := m.atBase.symm x
  apply Subtype.ext
  apply LinearMap.ext
  intro z
  change response a η u (C.val v) z = response a η v (C.val u) z
  rw [response_val,response_val]
  exact congrArg Subtype.val (H_sym _ _ m.frame.n.nonzero C.property z u v)

abbrev Q := normalizedRead a η m.e

theorem observe (u : Three K) (x : V K) :
    m.Q (m.action u x) = normalizedRead a η u x := by
  unfold Q
  rw [m.paired,m.one,End.one_apply]

theorem observed (u v : Three K) (x : V K) :
    m.Q (m.action u (m.action v x)) = m.Q (m.action v (m.action u x)) := by
  rw [m.observe,m.observe,m.paired]

theorem small : finrank K m.Q.ker ≤ 1 := by
  unfold Q
  rw [normalized_kernel,response_kernel]
  exact m.good.2

theorem high (u : Three K) (un : u ≠ 0)
    (lo : finrank K (m.Q.comp (m.action u)).range ≤ 2) :
    finrank K (blocked (B a η) u) = 2 := by
  have eq : m.Q.comp (m.action u) = normalizedRead a η u := LinearMap.ext (m.observe u)
  rw [eq] at lo
  have d := (normalizedRead a η u).finrank_range_add_finrank_ker
  rw [show finrank K (V K) = 4 by simp [V]] at d
  apply le_antisymm (at_two m.frame.n m.frame.low u un)
  have h : 2 ≤ finrank K (normalizedRead a η u).ker := by omega
  rw [normalized_kernel,response_kernel] at h
  exact h

end Model
end
end Rect33.Low.Six
#print axioms Rect33.Low.Six.Model.observed
