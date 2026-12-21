module

public import AtMostSix39
public import SharpLines40

@[expose] public section

/-! On a plane through a generic column, at most two middle
labels vanish on all matrices killing the plane. A generic word
in this eight-space therefore detects every first input. -/
namespace Length39.DoubleColumn
open Matrix Module MMRank Projection44 Rank38 Square39 Moving39 Rank344 Five39 High39
open High39.Last
noncomputable section
variable {K I : Type*} [Field K] [Fintype I]
variable {a : Square K I} {η θ : V K} {S : Set (V K)} {n : ℕ} {y : I → K}


structure Scene (a : Square K I) (η : V K) : Prop where
  prep : Prepared a η
  size : Fintype.card I = 39
  generic : ∀ G, η ∈ secondCols a G → secondCols a G = ⊤
  rect : RectBound K 3 33

theorem scene_of_data (A : Data a η S n) (rect : RectBound K 3 33) : Scene a η := by
  obtain ⟨f,hf⟩ := A.win.live
  obtain ⟨_,c,J,R,_,rd,_⟩ := A.win.center f hf
  exact ⟨A.win.prep,A.size,rd.av,rect⟩

omit [Fintype I] in
theorem pairRows_dim (hn : η ≠ 0) (out : θ ∉ Submodule.span K {η}) :
    finrank K (pairRows η θ) = 2 := by
  obtain ⟨x,hx,xe⟩ := unit_separate θ η out
  have strict : pairRows η θ < coordinateHyperplane η := by
    apply lt_of_le_not_ge inf_le_left
    intro back
    have h : θ ⬝ᵥ x = 0 := (back ((dotProduct_comm η x).trans xe)).2
    exact zero_ne_one (h.symm.trans ((dotProduct_comm _ _).trans hx))
  have tn : θ ≠ 0 := fun h => out (by rw [h]; exact Submodule.zero_mem _)
  let G := coordinateHyperplane η
  let H := coordinateHyperplane θ
  have lo := Submodule.finrank_lt_finrank_of_lt strict
  have d := Submodule.finrank_sup_add_finrank_inf_eq G H
  have hi := (G ⊔ H : Submodule K (V K)).finrank_le
  rw [show finrank K (V K) = 4 by simp [V]] at hi
  have dg : finrank K G = 3 := Nat.add_right_cancel (hyper_dim _ hn)
  have dh : finrank K H = 3 := Nat.add_right_cancel (hyper_dim _ tn)
  change finrank K (G ⊓ H : Submodule K (V K)) < finrank K G at lo
  rw [dg,dh] at d
  rw [dg] at lo
  exact (show ∀ m n : ℕ, m + n = 3 + 3 → m ≤ 4 → n < 3 → n = 2 by omega) _ _ d hi lo

def absent (a : Square K I) (η θ : V K) :=
  {i : I | ∀ w ∈ pairTarget a η θ, w i = 0}

namespace Scene
variable (A : Scene a η)
include A

theorem few [Infinite K] (out : θ ∉ Submodule.span K {η}) :
    (absent a η θ).ncard ≤ 2 := by
  let G := absent a η θ
  let L := secondCols a G
  let H := coordinateOrthogonal (pairRows η θ)
  have sub : L ≤ H := by
    apply iSup_le
    intro i
    rintro _ ⟨x,rfl⟩ h hh
    change h ⬝ᵥ (a.rotate.U i.val *ᵥ x) = 0
    rw [← Coefficients.alpha_hyperplaneInput_apply a.rotate.toCoefficients]
    apply i.property
    refine ⟨vecMulVec x h,?_,rfl⟩
    apply (mem_matricesInto _ _).mpr
    rintro _ ⟨r,rfl⟩
    rw [vecMulLinear_apply,vecMul_vecMulVec]
    exact Submodule.smul_mem _ _ hh
  have dh : finrank K H = 2 := by
    rw [show H = coordinateOrthogonal (pairRows η θ) from rfl,finrank_coordinateOrthogonal,
      pairRows_dim A.prep.hη out,Fintype.card_fin]
  have low : finrank K L ≤ 1 := by
    by_contra! hi
    have eq := Submodule.eq_of_le_of_finrank_le sub (dh.le.trans hi)
    have mem : η ∈ L := eq.ge (fun h hh =>
      (dotProduct_comm _ _).trans (show η ⬝ᵥ h = 0 from hh.1))
    have top : L = ⊤ := A.generic G mem
    have d := Submodule.finrank_mono sub
    rw [top,finrank_top,show finrank K (V K) = 4 by simp [V],dh] at d
    contradiction
  obtain ⟨T,hT,dT⟩ := extend_line L low
  have nz : a.rotate.toCoefficients.NonzeroTerms :=
    fun i => ⟨(A.prep.hn i).2.1,(A.prep.hn i).2.2,(A.prep.hn i).1⟩
  apply Length39.line_two a.rotate A.rect nz A.size.le G T dT
  intro i hi
  apply (mem_matricesInto _ _).mpr
  rintro _ ⟨v,rfl⟩
  change v ᵥ* (a.V i).transpose ∈ T
  rw [vecMul_transpose]
  exact hT ((le_iSup (fun j : G => (a.V j.val).mulVecLin.range) ⟨i,hi⟩) ⟨v,rfl⟩)

theorem guard [Infinite K] (out : θ ∉ Submodule.span K {η}) :
    ∃ b ∈ pairTarget a η θ,
      ∀ C : M4 K, a.toCoefficients.alpha C * b = 0 → C = 0 := by
  classical
  let G := absent a η θ
  let W := pairTarget a η θ
  let T (i : ↥Gᶜ) := (coordinateEval W i.val).ker
  have proper (i) : T i ≠ ⊤ := by
    intro e
    apply i.property
    intro b hb
    exact (show (⟨b,hb⟩ : W) ∈ T i by rw [e];trivial)
  obtain ⟨b,hb⟩ := Submodule.exists_forall_notMem_of_forall_ne_top T proper
  refine ⟨b.val,b.property,?_⟩
  intro C h
  have supp : ∀ i ∉ G, a.rotate.toCoefficients.gamma C i = 0 := by
    intro i hi
    exact (mul_eq_zero.mp (congrFun h i)).resolve_right (hb ⟨i,hi⟩)
  have kill (x : V K) : C *ᵥ x = 0 := by
    apply no_three a.rotate G ((A.few out).trans (by decide))
    intro v
    rw [← Matrix.mul_vecMulVec]
    exact a.rotate.mul_mem_span_of_gamma_supported G C supp _
  ext i j
  simpa using congrFun (kill (Pi.single j 1)) i

end Scene

end
end Length39.DoubleColumn

#print axioms Length39.DoubleColumn.Scene.guard
