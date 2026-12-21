module

public import RectSeparation

@[expose] public section

/-! Exact 3 by 4 by 4 matrix multiplication needs at least 32
products, over every field. -/
namespace Rank39
open Matrix Module Projection44 MMRank
noncomputable section
variable {K I : Type*} [Field K] [Fintype I]

variable (a : Rect K I) (η θ : V K)

open RectKernel

theorem undo_rescale (u : I → Kˣ) (h : presentation (a.rescale u) η) :
    presentation a η := by
  obtain ⟨t,w,ht,hw,⟨A,det,hu⟩,rep⟩ := h
  refine ⟨t,w,ht,hw,⟨A,det,?_⟩,rep⟩
  intro i
  obtain ⟨r,hr,he⟩ := hu i
  change (((u i)⁻¹ : Kˣ).val • a.U i) *ᵥ η = _ at he
  rw [smul_mulVec] at he
  let c := ((u i)⁻¹ : Kˣ).val
  refine ⟨c⁻¹*r,mul_ne_zero (inv_ne_zero (Units.ne_zero _)) hr,?_⟩
  rw [mul_smul,← he,inv_smul_smul₀ (show c ≠ 0 from Units.ne_zero _)]

theorem exclude31 [IsAlgClosed K] (hr : Fintype.card I = 31) (hn : a.toCoefficients.NonzeroTerms) :
    False := by
  classical
  let F := Sum.elim (fun i => (a.V i).mulVecLin.range)
    (fun p : I × I × Fin 4 => twoColumns a p.1 p.2.1 (Pi.single p.2.2 1))
  obtain ⟨f,hf,good⟩ := polynomial_open_matrixSubspaceGeneric (fun _ : Unit => (1 : M4 K)) F
  obtain ⟨q,hq,hd⟩ := RectDirection.direction_open a.U
  obtain ⟨g,hg,hcol⟩ := a.polynomial_open_supported_columns_with hn (by decide)
    (fun _ : Unit => f*q) (fun _ => mul_ne_zero hf hq)
  apply no_conic_family a hr g hg
  intro y hy
  obtain ⟨hη,hgen,ha,hb,hfull,he⟩ := hcol y hy
  have hp := he ()
  rw [map_mul,mul_ne_zero_iff] at hp
  have hreg : regularRect a y := by
    intro i hi
    apply LinearMap.injective_iff_surjective.mpr
    intro x
    have h := good y hp.1 (Sum.inl i) () (by rw [one_mulVec]; exact hi) x
    rw [one_mulVec] at h
    exact LinearMap.mem_range.mp h
  have safe : initialSafe a y := by
    intro i j k hj
    let L := twoColumns a i j (Pi.single k 1)
    have eq : L = ⊤ := by
      apply top_unique
      intro x _
      have h := good y hp.1 (Sum.inr (i,j,k)) () (by rw [one_mulVec]; exact hj) x
      rw [one_mulVec] at h
      exact h
    have hs := two_size a i j (Pi.single k 1)
    change finrank K L ≤ 2 at hs
    rw [eq,finrank_top,show finrank K (V K) = 4 by simp [V]] at hs
    omega
  obtain ⟨u,core,hF⟩ := a.exists_rescale_normalized_hyperplane_of_supported
    hn y hη hgen ha hb hfull
  have h1 := core.one_mem
  have hnz := core.restricted_nz
  rw [hF] at h1 hnz
  let scale := fun i => ((u i)⁻¹ : Kˣ).val
  have hn0 : ∀ i, scale i ≠ 0 := fun _ => Units.ne_zero _
  have n : Normal (a.rescale u) y :=
    ⟨hη,hreg,(matrixColumnGeneric_smul_iff a.U scale hn0 y).mpr hgen,h1,hnz⟩
  have dir := RectDirection.direction_scale a.U y (hd y hp.2) scale hn0
  obtain ⟨sep,rep⟩ := normal_presentation (a.rescale u) y hr n safe dir (fun i => (hn i).2.1)
  refine ⟨hη,?_,sep,undo_rescale a y u rep⟩
  intro i he'
  apply nonzero_points _ _ n i
  change (scale i • a.U i) *ᵥ y = 0
  rw [smul_mulVec,show a.U i *ᵥ y = 0 from he',smul_zero]

theorem rectangular_bound (a : Rect K I) : 32 ≤ Fintype.card I :=
  a.length_gt_of_no_normalized_algClosure (by decide) (by decide) 31
    (fun b h => exclude31 b (Fintype.card_fin 31) h.nonzero_terms)

omit [Fintype I] in
theorem rectangular_three : RectBound K 3 32 := by
  intro n b
  simpa only [Fintype.card_fin] using rectangular_bound b.rotate

theorem rectangular_length_ge_32
    (left : I → (Matrix (Fin 3) (Fin 4) K →ₗ[K] K))
    (right : I → (Matrix (Fin 4) (Fin 4) K →ₗ[K] K))
    (out : I → Matrix (Fin 3) (Fin 4) K)
    (h : ∀ A B, A * B = ∑ i, (left i A * right i B) • out i) :
    32 ≤ Fintype.card I := by
  obtain ⟨b⟩ := Rank344.from_linear_forms left right out h
  exact rectangular_bound b.rotate.rotate

end
end Rank39

#print axioms Rank39.rectangular_length_ge_32
