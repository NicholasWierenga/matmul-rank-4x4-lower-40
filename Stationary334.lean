module

public import Fixed334

@[expose] public section

/-! When z = 2, the physical first space is spanned by the six
atoms and does not move under another z = 2 normalization. A
one-dimensional compatible space would give a forbidden lift. -/
namespace Rank334
open MMRank Matrix Module Rank344
noncomputable section
variable {K I : Type*} [Field K] [Fintype I] [IsAlgClosed K]
variable (a : Alg K I) (η : P K) (w : Window a η) (hz : finrank K (Z a η) = 2)
include w hz

omit [IsAlgClosed K] in
theorem six_eq : finrank K (D a η) = 6 ∧ finrank K (E a η) = 6 := by
  have l := w.low
  have h := w.ehigh
  have d := w.de
  omega

omit [IsAlgClosed K] in
theorem fixed_two (s : I → Kˣ) (θ : P K) (W : Window (a.rescale s) θ)
    (Z' : finrank K (Z (a.rescale s) θ) = 2) :
    compatible (a.rescale s) θ = compatible a η := by
  obtain ⟨d,e⟩ := six_eq a η w hz
  have eq : E a η = D a η :=
    (Submodule.eq_of_le_of_finrank_le (le_mul_of_one_mem _ _ w.one) (e.le.trans d.ge)).symm
  have h := persistent a η w.nonzero w.one w.gen eq θ W.nonzero s W.one
  have p := Submodule.eq_of_le_of_finrank_le h (by
    rw [dim_phys,dim_phys,e,(six_eq _ _ W Z').2])
  exact le_antisymm (fun _ hD C hc => hD C (p.le hc)) (fun _ hD C hc => hD C (p.ge hc))

local instance : AddCommGroup (compatible a η) := Submodule.addCommGroup (R := K) (M := Col K) _

omit [IsAlgClosed K] in
theorem two_small (dim : finrank K (compatible a η) ≤ 1) :
    (family a η w.toNormal).range = ambient a η := by
  apply Submodule.eq_of_le_of_finrank_le (family_range a η w.toNormal)
  rw [LinearMap.finrank_range_of_inj (family_inj a η w.toNormal),hz]
  exact (ambient_dim a η w.toNormal).trans (Nat.mul_le_mul_left 2 dim)

omit w hz [IsAlgClosed K] in
theorem regular_open (D : Col K) :
    OpenSet (fun θ : P K => ∀ i : I,
      θ ∈ ((a.V i).mulVecLin.comp D).range → Function.Surjective ((a.V i).mulVecLin.comp D)) := by
  obtain ⟨p,hn,h⟩ := polynomial_open_matrixSubspaceGeneric
    (fun _ : Unit => (1 : Matrix (Fin 3) (Fin 3) K)) (fun i => ((a.V i).mulVecLin.comp D).range)
  refine ⟨p,hn,?_⟩
  intro y he i hi x
  have e := h y he i () (by rw [one_mulVec];exact hi) x
  rw [one_mulVec] at e
  exact e

omit w hz [IsAlgClosed K] in
theorem no_saturated_fixed (w : Window a η)
    (D : Col K) (hd : D ∈ compatible a η) (inj : Function.Injective D)
    (full : (family a η w.toNormal).range = ambient a η)
    (reg : ∀ i : I, η ∈ ((a.V i).mulVecLin.comp D).range →
      Function.Surjective ((a.V i).mulVecLin.comp D)) : False := by
  apply no_kill a η w.toNormal D inj
  intro i u hu
  obtain ⟨c,hc⟩ := Submodule.mem_span_singleton.mp (line_value a η w.toNormal full D hd i u hu)
  by_cases z : c = 0
  · rw [← hc,z,zero_smul]
  let T := (a.V i).mulVecLin.comp D
  have mem : η ∈ T.range := (Submodule.smul_mem_iff _ z).mp (by rw [hc]; exact ⟨u,rfl⟩)
  have ti : Function.Injective T := LinearMap.injective_iff_surjective.mpr (reg i mem)
  let H := (label a η i).ker
  let L := Submodule.span K {η}
  have sub : (T.domRestrict H).range ≤ L := by
    rintro _ ⟨x,rfl⟩
    exact line_value a η w.toNormal full D hd i x.val x.property
  have low : Function.Injective (T.domRestrict H) := by
    intro x y h
    exact Subtype.ext (ti h)
  have d := Submodule.finrank_mono sub
  rw [LinearMap.finrank_range_of_inj low,show finrank K L = 1 from finrank_span_singleton w.nonzero] at d
  exact False.elim ((by decide : ¬ 2 ≤ 1) ((label_kernel a η i).trans d))

end
end Rank334

#print axioms Rank334.fixed_two
#print axioms Rank334.no_saturated_fixed
