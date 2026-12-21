module

public import RootRows344
public import EigenRead344

@[expose] public section

/-! Every eigenfunctional sees at least two active root labels
outside the projected predecessor. -/
namespace Rect33.Low.Six
open Matrix Module MMRank Projection44 Rank344 Rank39 Rank38 Square39
noncomputable section
open scoped Classical
variable {K I : Type*} [Field K] [Fintype I] {a : Rect K I} {η : V K}
local instance : AddCommGroup (coordinateHyperplane η) :=
  Submodule.addCommGroup (R:=K) (M:=V K) _
local instance : AddCommGroup (Z a η) :=
  Submodule.addCommGroup (R:=K) (M:=I → K) _
open Rect33.Orbit
namespace Chart
variable {h : Chart a η} {l : Dual K (V K)} {c : K}

abbrev visible (h : Chart a η) (l : Dual K (V K)) :=
  h.R.map (l.compRight K)

abbrev blind (h : Chart a η) (l : Dual K (V K)) :=
  (h.visible l).dualCoannihilator

theorem blind_iff (f : coordinateHyperplane η) :
    f ∈ h.blind l ↔ ∀ g ∈ h.R, l (g f) = 0 := by
  rw [blind,Submodule.mem_dualCoannihilator]
  refine ⟨fun h g hg => h _ ⟨g,hg,rfl⟩,?_⟩
  rintro hv _ ⟨g,hg,rfl⟩
  exact hv g hg

variable [IsAlgClosed K] [CharZero K] (r : Root h l c)
include r

theorem away (f : coordinateHyperplane η) (hf : f ∈ h.blind l)
    (i : I) (on : h.onConic i) (diff : h.labelX i ≠ c) :
    l (f.val ᵥ* a.V i) = 0 := by
  have van := (blind_iff _).mp hf _ (h.in_pre i on)
  change l (h.X (f.val ᵥ* a.V i) - h.labelX i • (f.val ᵥ* a.V i)) = 0 at van
  rw [map_sub,r.eigen,map_smul,smul_eq_mul,← sub_mul] at van
  exact (mul_eq_zero.mp van).resolve_left (sub_ne_zero.mpr diff.symm)

def firing (_h : Chart a η) (l : Dual K (V K)) (f : coordinateHyperplane η) :=
  {i : I | i ∈ liveSet a η ∧ l (f.val ᵥ* a.V i) ≠ 0}

omit r [IsAlgClosed K] [CharZero K] in
theorem fires (h : Chart a η) (l : Dual K (V K)) (ln : l ≠ 0) (f : V K) (fn : f ≠ 0) :
    ∃ i ∈ liveSet a η, l (f ᵥ* a.V i) ≠ 0 := by
  obtain ⟨v,vn⟩ := DFunLike.ne_iff.mp ln
  obtain ⟨x,hx⟩ := exists_dotProduct_eq_one _ fn
  have e := h.detect l f x v
  by_contra! no
  apply vn
  rw [dotProduct_comm,hx,one_mul] at e
  rw [e]
  apply Finset.sum_eq_zero
  intro i _
  by_cases hi : i ∈ liveSet a η
  · rw [no i hi,mul_zero]
  rw [h.outside i hi,zero_mul,zero_mul]

omit r [IsAlgClosed K] [CharZero K] in
theorem also_fires (f : coordinateHyperplane η) (i : I) (hi : i ∈ h.firing l f) :
    ∃ j ∈ h.firing l f, j ≠ i := by
  obtain ⟨v,hv⟩ := h.inside i hi.1
  have e := h.detect l f.val η v
  rw [dotProduct_comm,show η ⬝ᵥ f.val = 0 from f.property,zero_mul] at e
  by_contra! no
  have single (j : I) (_ : j ∈ Finset.univ) (diff : j ≠ i) :
      h.coeff v j * rectWord a η h.e j * l (f.val ᵥ* a.V j) = 0 := by
    by_cases hj : j ∈ liveSet a η
    · have z : l (f.val ᵥ* a.V j) = 0 := by_contra fun hn => diff (no j ⟨hj,hn⟩)
      rw [z,mul_zero]
    rw [h.outside j hj,zero_mul,zero_mul]
  rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ _) single,h.base] at e
  exact mul_ne_zero (mul_ne_zero hv (h.live i)) hi.2 e.symm

theorem shoots (f : coordinateHyperplane η) (hf : f ∈ h.blind l) :
    h.firing l f ⊆ h.slots c := by
  intro i hi
  have on := h.active_on i hi.1
  exact ⟨on,by_contra fun diff => hi.2 (away r f hf i on diff)⟩

omit [IsAlgClosed K] [CharZero K] in
theorem shoots_two (f : coordinateHyperplane η) (fn : f.val ≠ 0) :
    2 ≤ (h.firing l f).ncard := by
  obtain ⟨i,hi,hn⟩ := fires h l r.ln f.val fn
  obtain ⟨j,hj,diff⟩ := also_fires (h:=h) (l:=l) f i ⟨hi,hn⟩
  have sub : ({j,i} : Set I) ⊆ h.firing l f := Set.insert_subset hj
    (Set.singleton_subset_iff.mpr ⟨hi,hn⟩)
  have le := Set.ncard_le_ncard sub
  rwa [Set.ncard_pair diff] at le

end Chart
end
end Rect33.Low.Six
#print axioms Rect33.Low.Six.Chart.shoots_two
