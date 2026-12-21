module

public import ThinRows
public import ProbePlanes
public import Window

@[expose] public section

/-! Include the three-plane test in the choice of the normalizing
column for every prospective length-38 formula. -/
namespace Moving39
open Matrix Module MMRank Projection44 Rank38 Square39
noncomputable section
variable {K I : Type*} [Field K] [Fintype I]
variable (a : Square K I) (η : V K)


theorem thin_open [Infinite K] (hn : a.toCoefficients.NonzeroTerms) (hr : Fintype.card I = 38) :
    ∃ S : Set (V K), OpenLine K S ∧ S.Nonempty ∧ ∀ y ∈ S, Thin a y := by
  by_cases small : ∀ i, rowRank a i ≤ 2
  case neg =>
    push Not at small
    obtain ⟨i,hi⟩ := small
    exact high_rows a i hi
  obtain ⟨i,j,k,da,db,dc,ab,ac,bc,full⟩ := three_kernels a hn hr small
  obtain ⟨θ,inj⟩ := some_probe _ _ _ da db dc ab ac bc full
  refine ⟨_,probe_open (rowKernel a i) (rowKernel a j) (rowKernel a k),⟨θ,inj⟩,?_⟩
  intro y hy H dh sub all
  exact all k (avoids_one _ _ _ y hy H dh sub (all i) (all j))

theorem thin_prepare [Infinite K] (hn : a.toCoefficients.NonzeroTerms)
    (hr : Fintype.card I = 38) :
    ∃ b : Square K I, ∃ θ, Thin b θ ∧ Prepared b θ ∧
      ∀ G, θ ∈ secondCols b G → secondCols b G = ⊤ := by
  classical
  let Vspaces := Sum.elim (fun i => (a.V i).mulVecLin.range) (secondCols a)
  obtain ⟨f,hf,good⟩ := polynomial_open_matrixSubspaceGeneric (fun _ : Unit => (1 : M4 K)) Vspaces
  obtain ⟨q,hq,hd⟩ := direction_open a.U
  obtain ⟨g,hg,hcol⟩ := a.polynomial_open_supported_columns_with hn (by decide)
    (fun _ : Unit => f*q) (fun _ => mul_ne_zero hf hq)
  obtain ⟨θ,hθg⟩ := exists_eval_all_ne_zero (fun _ : Unit => g) (fun _ => hg)
  obtain ⟨S,op,ne,thin⟩ := thin_open a hn hr
  obtain ⟨θ,ht,hgθ⟩ := meet_open S _ op (polynomial_line g) ne ⟨θ,hθg ()⟩
  obtain ⟨hθ,hgen,ha,hb,hfull,he⟩ := hcol θ hgθ
  have hfg := he ()
  rw [map_mul,mul_ne_zero_iff] at hfg
  have hall (i) (hi : θ ∈ Vspaces i) : Vspaces i = ⊤ := by
    apply top_unique
    intro x _
    simpa only [one_mulVec] using good θ hfg.1 i () (by simpa only [one_mulVec] using hi) x
  have hreg : regular a θ := by
    intro i hi
    exact LinearMap.injective_iff_surjective.mpr (LinearMap.range_eq_top.mp
      (hall (Sum.inl i) hi))
  obtain ⟨u,core,hF⟩ := a.exists_rescale_normalized_hyperplane_of_supported
    hn θ hθ hgen ha hb hfull
  have h1 := core.one_mem
  have hnz := core.restricted_nz
  rw [hF] at h1 hnz
  let c := fun i => ((u i)⁻¹ : Kˣ).val
  have hc : ∀ i, c i ≠ 0 := fun i => Units.ne_zero _
  exact ⟨a.rescale u,θ,thin θ ht,⟨hθ,(matrixColumnGeneric_smul_iff a.U c hc θ).mpr hgen,hreg,
    core.nonzero_terms,h1,hnz,direction_scale a.U θ (hd θ hfg.2) c hc⟩,
    fun G => hall (Sum.inr G)⟩


theorem thin_window [Infinite K] (hn : a.toCoefficients.NonzeroTerms)
    (hr : Fintype.card I = 38) :
    ∃ b : Square K I, ∃ θ S n, Thin b θ ∧ Window b θ S n := by
  obtain ⟨b,θ,good,prep,av⟩ := thin_prepare a hn hr
  obtain ⟨S,n,w⟩ := window_exists b θ prep av
  exact ⟨b,θ,S,n,good,w⟩

end
end Moving39
