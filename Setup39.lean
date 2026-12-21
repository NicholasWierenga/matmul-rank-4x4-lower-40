module

public import KernelPlanes39

@[expose] public section

/-! Choose the normalizing column in any further nonempty
open set while retaining the label and chart properties. -/
namespace Length39
open Matrix Module MMRank Projection44 Rank38 Square39 Moving39 Rank344 Five39 High39
noncomputable section
variable {K I : Type*} [Field K] [Fintype I]
variable {a : Square K I} {η : V K} {J : Chart K} {u : P3 K}
variable {S : Set (V K)} {f g r s : V K}
variable {R : Test K} {n : ℕ}

open High39.Last
theorem prepare_at (a : Square K I) [Infinite K] (hn : a.toCoefficients.NonzeroTerms)
    (hr : Fintype.card I = 39) (W : Set (V K)) (opW : OpenLine K W) (neW : W.Nonempty) :
    ∃ u : I → Kˣ, ∃ θ ∈ W, Maximal (a.rescale u) θ ∧ Thin (a.rescale u) θ ∧
      Triples (a.rescale u) θ ∧ Prepared (a.rescale u) θ ∧
      ∀ G, θ ∈ secondCols (a.rescale u) G → secondCols (a.rescale u) G = ⊤ := by
  classical
  let Vspaces := Sum.elim (fun i => (a.V i).mulVecLin.range) (secondCols a)
  obtain ⟨f,hf,good⟩ := polynomial_open_matrixSubspaceGeneric (fun _ : Unit => (1 : M4 K)) Vspaces
  obtain ⟨q,hq,hd⟩ := direction_open a.U
  obtain ⟨g,hg,hcol⟩ := a.polynomial_open_supported_columns_with hn (by decide)
    (fun _ : Unit => f*q) (fun _ => mul_ne_zero hf hq)
  obtain ⟨θ,hθg⟩ := exists_eval_all_ne_zero (fun _ : Unit => g) (fun _ => hg)
  obtain ⟨S,op,ne,thin⟩ := Length39.thin_open a hn hr
  obtain ⟨T,t,tn,mx⟩ := maximal_open a
  obtain ⟨U,u,un,tr⟩ := triples_open a
  obtain ⟨θ,hw,tu,mt,ht,hgθ⟩ := meet_open W _ opW (u.inter (t.inter (op.inter (polynomial_line g)))) neW
    (meet_open U _ u (t.inter (op.inter (polynomial_line g))) un
    (meet_open T _ t (op.inter (polynomial_line g)) tn
      (meet_open S _ op (polynomial_line g) ne ⟨θ,hθg ()⟩)))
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
  exact ⟨u,θ,hw,max_rescale a θ (mx θ mt) u,thin θ ht,tr θ tu,⟨hθ,(matrixColumnGeneric_smul_iff a.U c hc θ).mpr hgen,hreg,
    core.nonzero_terms,h1,hnz,direction_scale a.U θ (hd θ hfg.2) c hc⟩,
    fun G => hall (Sum.inr G)⟩




structure Data (a : Square K I) (η : V K) (S : Set (V K)) (n : ℕ) : Prop where
  size : Fintype.card I = 39
  max : Maximal a η
  thin : Thin a η
  triples : Triples a η
  win : Window a η S n

theorem window_at [Infinite K] (a : Square K I) (hn : a.toCoefficients.NonzeroTerms)
    (hr : Fintype.card I = 39) (W : Set (V K)) (opW : OpenLine K W) (neW : W.Nonempty) :
    ∃ c : I → Kˣ, ∃ θ ∈ W, ∃ T m, Data (a.rescale c) θ T m := by
  obtain ⟨c,θ,hw,mx,th,tr,p,av⟩ := prepare_at a hn hr W opW neW
  obtain ⟨T,m,G⟩ := window_exists (a.rescale c) θ p av
  exact ⟨c,θ,hw,T,m,hr,mx,th,tr,G⟩

end
end Length39
