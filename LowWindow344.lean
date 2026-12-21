module

public import PlaneOpen344
public import RawResponse344
public import Light344

@[expose] public section

/-! Every nonempty polynomial open set contains a normalized
window with second conductor dimension between four and six. -/
namespace Rect33.Two
open Matrix Module MMRank Projection44 Rank344 Rank39
noncomputable section
open scoped Classical
variable {K I : Type*} [Field K] [Fintype I]

variable [IsAlgClosed K] (a : Rect K I) (hr : Fintype.card I = 32)
    (hn : a.toCoefficients.NonzeroTerms)

include hr in
theorem good_of_high (η : V K) (c : I → Kˣ)
    (n : Normal (a.rescale c) η) (safe : GenericDeletion (a.rescale c) η)
    (z : 7 ≤ finrank K (Z (a.rescale c) η)) : Good a η := by
  obtain ⟨_,big,four,low,_⟩ := high_four hr n z safe
  have gt : 19 ≤ finrank K (dualTest (a.rescale c) η).range := by
    by_contra! small
    exact Eighteen.exclude_eighteen hr n z safe four (by omega)
  rw [dual_scale] at gt
  refine ⟨n.nonzero,?_,?_,?_⟩
  · intro i
    have h := n.one
    rw [← rectWord_range _ _ n.nonzero] at h
    obtain ⟨r,he⟩ := h
    refine ⟨_,⟨r,rfl⟩,?_⟩
    intro zero
    have hz := congrFun he i
    rw [word_scale,zero,mul_zero] at hz
    exact zero_ne_one hz
  · have d := LinearMap.finrank_range_add_finrank_ker (K:=K) (V:=I → K)
      (V₂:=Double K) (dualTest a η)
    rw [Module.finrank_fintype_fun_eq_card,hr] at d
    unfold silent
    omega
  intro θ
  exact (quiet_size (a.rescale c) η θ big four).trans (undo_quiet a η θ c)

include hn in
theorem normal_open (p : MvPolynomial (Fin 4) K) (pn : p ≠ 0) :
    ∃ g : MvPolynomial (Fin 4) K, g ≠ 0 ∧
      ∀ y, MvPolynomial.eval y g ≠ 0 → MvPolynomial.eval y p ≠ 0 ∧
        ∃ c, Normal (a.rescale c) y ∧ GenericDeletion (a.rescale c) y := by
  obtain ⟨f,hf,good⟩ := polynomial_open_matrixSubspaceGeneric
    (fun _ : Unit => (1 : M4 K)) (fun i => (a.V i).mulVecLin.range)
  obtain ⟨q,hq,hd⟩ := generic_open a
  obtain ⟨g,hg,hcol⟩ := a.polynomial_open_supported_columns_with hn (by decide)
    (fun _ : Unit => p*(f*q)) (fun _ => mul_ne_zero pn (mul_ne_zero hf hq))
  refine ⟨g,hg,?_⟩
  intro y hy
  obtain ⟨hη,hgen,ha,hb,hfull,he⟩ := hcol y hy
  have hp := he ()
  rw [map_mul,mul_ne_zero_iff,map_mul,mul_ne_zero_iff] at hp
  have hreg : RectKernel.regularRect a y := by
    intro i hi
    apply LinearMap.injective_iff_surjective.mpr
    intro x
    have h := good y hp.2.1 i () (by rw [one_mulVec]; exact hi) x
    rw [one_mulVec] at h
    exact LinearMap.mem_range.mp h
  obtain ⟨u,core,hF⟩ := a.exists_rescale_normalized_hyperplane_of_supported
    hn y hη hgen ha hb hfull
  have h1 := core.one_mem
  have hnz := core.restricted_nz
  rw [hF] at h1 hnz
  let scale := fun i => ((u i)⁻¹ : Kˣ).val
  have hn0 : ∀ i, scale i ≠ 0 := fun _ => Units.ne_zero _
  have n : Normal (a.rescale u) y :=
    ⟨hη,hreg,(matrixColumnGeneric_smul_iff a.U scale hn0 y).mpr hgen,h1,hnz⟩
  exact ⟨hp.1,u,n,generic_rescale y a u (hd y hp.2.2)⟩

include hr hn in
theorem low_window (p : MvPolynomial (Fin 4) K) (pn : p ≠ 0) :
    ∃ y, MvPolynomial.eval y p ≠ 0 ∧ ∃ c,
      Normal (a.rescale c) y ∧ GenericDeletion (a.rescale c) y ∧
      4 ≤ finrank K (Z (a.rescale c) y) ∧ finrank K (Z (a.rescale c) y) ≤ 6 := by
  obtain ⟨g,hg,good⟩ := normal_open a hn p pn
  by_contra no
  apply not_generically_good a hr hn g hg
  intro y hy
  obtain ⟨ok,c,n,safe⟩ := good y hy
  apply good_of_high a hr y c n safe
  by_contra! low
  have b := (bounds _ _ hr n).zlow
  exact no ⟨y,ok,c,n,safe,b,Nat.le_of_lt_succ low⟩

end
end Rect33.Two

#print axioms Rect33.Two.good_of_high
#print axioms Rect33.Two.low_window

