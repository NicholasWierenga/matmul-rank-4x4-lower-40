module

public import ColumnPlane

@[expose] public section

/-! An open set of rows meets a suitable incident hyperplane.
For two good planes meeting that open set, find an open set
of other centers with the same overlap property. -/
namespace Five39
open Matrix Module MMRank Projection44 Rank38 Square39 Moving39 Rank344
noncomputable section
variable {K I : Type*} [Field K] [Fintype I]
variable {a : Square K I} {η : V K} {J : Chart K} {u : P3 K}
variable {S : Set (V K)} {f g r s : V K}
variable {U : Set (V K)} {z : V K}

omit [Fintype I] in
theorem unit_separate (x y : V K) (out : x ∉ Submodule.span K {y}) :
    ∃ q, q ⬝ᵥ x = 1 ∧ q ⬝ᵥ y = 0 := by
  obtain ⟨q,nz,zero⟩ := separate_row _ _ out
  refine ⟨(x ⬝ᵥ q)⁻¹ • q,?_,?_⟩
  · rw [smul_dotProduct,dotProduct_comm q x,smul_eq_mul,inv_mul_cancel₀ nz]
  rw [smul_dotProduct,dotProduct_comm q y,zero y (Submodule.subset_span (Set.mem_singleton _)),smul_zero]

def along (x y : V K) : End K (V K) :=
  (dotProductBilin K K y).smulRight x - (dotProductBilin K K x).smulRight y

omit [Fintype I] in
theorem along_orth (x y z : V K) : z ⬝ᵥ along x y z = 0 := by
  change z ⬝ᵥ ((y ⬝ᵥ z) • x - (x ⬝ᵥ z) • y) = 0
  rw [dotProduct_sub,dotProduct_smul,dotProduct_smul,dotProduct_comm z x,
    dotProduct_comm z y,smul_eq_mul,smul_eq_mul,mul_comm,sub_self]

omit [Fintype I] in
theorem along_fix {x y z : V K} (hx : x ⬝ᵥ z = 0) (hy : y ⬝ᵥ z = 1) :
    along x y z = x := by
  change (y ⬝ᵥ z) • x - (x ⬝ᵥ z) • y = x
  rw [hx,hy,zero_smul,one_smul,sub_zero]

omit [Fintype I] in
theorem along_in {x y h : V K} (hx : h ⬝ᵥ x = 0) (hy : h ⬝ᵥ y = 0) (z : V K) :
    h ⬝ᵥ along x y z = 0 := by
  change h ⬝ᵥ ((y ⬝ᵥ z) • x - (x ⬝ᵥ z) • y) = 0
  rw [dotProduct_sub,dotProduct_smul,dotProduct_smul,hx,hy,smul_zero,smul_zero,sub_zero]

namespace Anchor
variable (A : Anchor a η r S) [Infinite K]
include A

theorem open_row (op : OpenLine K U) (ne : U.Nonempty) :
    ∃ f, Here S r f ∧ ∃ z ∈ U, z ∉ Submodule.span K {r} ∧ f ⬝ᵥ z = 0 := by
  obtain ⟨p,hp,hr⟩ := A.live
  have pn := (A.win.center _ hp).1
  obtain ⟨x,out,hx,_⟩ := choose_axis A.rn pn pn
  obtain ⟨q,hq,hqr⟩ := unit_separate x r out
  let B := along p q
  have xgood : x ∈ B ⁻¹' S := by
    change along p q x ∈ S
    rwa [along_fix hx hq]
  obtain ⟨z,hz,hs,zo⟩ := meet_open U _ op
    ((A.win.line.preimage B).inter (outside_open (Submodule.span K {r})))
    ne ⟨x,xgood,out⟩
  exact ⟨B z,⟨hs,(dotProduct_comm _ _).trans (along_in ((dotProduct_comm _ _).trans hr)
    ((dotProduct_comm _ _).trans hqr) z)⟩,z,hz,zo,
    (dotProduct_comm _ _).trans (along_orth _ _ _)⟩

end Anchor
end
end Five39
