module

public import TripleOpen

@[expose] public section

/-! Choose the column preserving triples together with the
earlier normalization and maximal-rank hypotheses. -/
namespace High39.Last
open Matrix Module MMRank Projection44 Rank38 Square39 Moving39 Rank344 Five39 High39.Growth
noncomputable section
variable {K I : Type*} [Field K] [Fintype I]
variable {a : Square K I} {η : V K} {J : Chart K} {u : P3 K}
variable {S : Set (V K)} {f g r s : V K}
variable {v : V K}

theorem prepare_three (a : Square K I) [Infinite K] (hn : a.toCoefficients.NonzeroTerms)
    (hr : Fintype.card I = 38) :
    ∃ b : Square K I, ∃ θ, Maximal b θ ∧ Thin b θ ∧ Triples b θ ∧ Prepared b θ ∧
      ∀ G, θ ∈ secondCols b G → secondCols b G = ⊤ := by
  classical
  let Vspaces := Sum.elim (fun i => (a.V i).mulVecLin.range) (secondCols a)
  obtain ⟨f,hf,good⟩ := polynomial_open_matrixSubspaceGeneric (fun _ : Unit => (1 : M4 K)) Vspaces
  obtain ⟨q,hq,hd⟩ := direction_open a.U
  obtain ⟨g,hg,hcol⟩ := a.polynomial_open_supported_columns_with hn (by decide)
    (fun _ : Unit => f*q) (fun _ => mul_ne_zero hf hq)
  obtain ⟨θ,hθg⟩ := exists_eval_all_ne_zero (fun _ : Unit => g) (fun _ => hg)
  obtain ⟨S,op,ne,thin⟩ := thin_open a hn hr
  obtain ⟨T,t,tn,mx⟩ := maximal_open a
  obtain ⟨U,u,un,tr⟩ := triples_open a
  obtain ⟨θ,tu,mt,ht,hgθ⟩ := meet_open U _ u (t.inter (op.inter (polynomial_line g))) un
    (meet_open T _ t (op.inter (polynomial_line g)) tn
      (meet_open S _ op (polynomial_line g) ne ⟨θ,hθg ()⟩))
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
  exact ⟨a.rescale u,θ,max_rescale a θ (mx θ mt) u,thin θ ht,tr θ tu,⟨hθ,(matrixColumnGeneric_smul_iff a.U c hc θ).mpr hgen,hreg,
    core.nonzero_terms,h1,hnz,direction_scale a.U θ (hd θ hfg.2) c hc⟩,
    fun G => hall (Sum.inr G)⟩



theorem only_pair [IsAlgClosed K] {n : ℕ} (G : Window a η S n) (hr : Fintype.card I = 38)
    (mx : Maximal a η) (thin : Thin a η) : n = 6 ∧ finrank K (fullZ a η) = 5 := by
  have lo := G.five hr thin
  have h := G.defect_number
  have hi := full_upper G hr thin
  have n5 : n ≠ 5 := fun e => exclude_five (e ▸ G) hr mx thin
  have n8 : n ≠ 8 := by
    intro e
    have d := eight_forces_seven (e ▸ G) hr thin
    exact exclude_fixed G hr (by constructor <;> omega)
  have n7 : n ≠ 7 := by
    intro e
    have top := Planes.not_seven (e ▸ G) hr
    have bad : finrank K (fullZ a η) ≠ 6 := fun d => Transfer.no_seven_six (e ▸ G) hr d
    exact exclude_fixed G hr (by constructor <;> omega)
  have e : n = 6 := by omega
  refine ⟨e,?_⟩
  have d := four_at_six (e ▸ G) hr
  have top : finrank K (fullZ a η) ≤ 5 := by
    by_contra! high
    have := at_least_seven G hr high
    omega
  by_contra bad
  exact exclude_fixed G hr (by constructor <;> omega)

theorem last_setup [IsAlgClosed K] (a : Square K I) (hn : a.toCoefficients.NonzeroTerms)
    (hr : Fintype.card I = 38) :
    ∃ b : Square K I, ∃ θ T v, Maximal b θ ∧ Thin b θ ∧ Triples b θ ∧ Setting b θ T v := by
  obtain ⟨b,θ,mx,thin,three,prep,av⟩ := prepare_three a hn hr
  obtain ⟨S,n,G⟩ := window_exists b θ prep av
  obtain ⟨e,d⟩ := only_pair G hr mx thin
  obtain ⟨T,v,A⟩ := set_up (e ▸ G) d
  exact ⟨b,θ,T,v,mx,thin,three,A⟩

end
end High39.Last
#print axioms High39.Last.triples_open
#print axioms High39.Last.only_pair
#print axioms High39.Last.last_setup
