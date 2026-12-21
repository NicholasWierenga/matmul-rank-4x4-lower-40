module

public import AtMostSix39

@[expose] public section

/-! Generic normalization on a common open set for each starting algorithm. -/
namespace Length39
open Matrix Module MMRank Projection44 Rank38 Square39 Moving39 Rank344 Five39 High39
noncomputable section
variable {K I : Type*} [Field K] [Fintype I]
variable {a : Square K I} {η : V K} {J : Chart K} {u : P3 K}
variable {S : Set (V K)} {f g r s : V K}
variable {R : Test K} {n : ℕ}

open High39.Last
theorem data_open (a : Square K I) [Infinite K] (hn : a.toCoefficients.NonzeroTerms)
    (hr : Fintype.card I = 39) :
    ∃ W : Set (V K), OpenLine K W ∧ W.Nonempty ∧
      ∀ y ∈ W, ∃ c T n, Data (a.rescale c) y T n := by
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
  refine ⟨_,u.inter (t.inter (op.inter (polynomial_line g))),?_,?_⟩
  · exact meet_open U _ u (t.inter (op.inter (polynomial_line g))) un
      (meet_open T _ t (op.inter (polynomial_line g)) tn
        (meet_open S _ op (polynomial_line g) ne ⟨θ,hθg ()⟩))
  rintro θ ⟨tu,mt,ht,hgθ⟩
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
  have prep : Prepared (a.rescale u) θ :=
    ⟨hθ,(matrixColumnGeneric_smul_iff a.U c hc θ).mpr hgen,hreg,
      core.nonzero_terms,h1,hnz,direction_scale a.U θ (hd θ hfg.2) c hc⟩
  obtain ⟨D,n,H⟩ := window_exists (a.rescale u) θ prep (fun G => hall (Sum.inr G))
  exact ⟨u,D,n,hr,max_rescale a θ (mx θ mt) u,thin θ ht,tr θ tu,H⟩

/-- A cap uniform in the choice of normalization. -/
def AllAtMost (K I : Type*) [Field K] [Fintype I] (n : ℕ) : Prop :=
  ∀ {a : Square K I} {y : V K} {T : Set (V K)} {m : ℕ}, Data a y T m → m ≤ n

/-- The full second conductor bound at a generic column of any rotation. -/
def FullAtMost (K I : Type*) [Field K] [Fintype I] (n : ℕ) : Prop :=
  ∀ a : Square K I, a.toCoefficients.NonzeroTerms →
    ∃ T : Set (V K), OpenLine K T ∧ T.Nonempty ∧
      ∀ y ∈ T, finrank K (fullZ a y) ≤ n

theorem all_six [IsAlgClosed K] : AllAtMost K I 6 :=
  fun {_ _ _ _} d => d.six

theorem full_of_all [Infinite K] (hr : Fintype.card I = 39) (bound : AllAtMost K I n) :
    FullAtMost K I n := by
  intro b hn
  obtain ⟨W,op,ne,work⟩ := data_open b hn hr
  refine ⟨W,op,ne,?_⟩
  intro y hy
  obtain ⟨c,T,m,G⟩ := work y hy
  rw [← full_dim_rescale b y G.win.prep.hη c]
  exact G.possible.full.trans (bound G)

theorem data_open_three (a : Square K I) [Infinite K] (hn : a.toCoefficients.NonzeroTerms)
    (hr : Fintype.card I = 39) (cap : AllAtMost K I 3)
    (small : ∀ {b : Square K I} {y : V K} {T : Set (V K)} {m : ℕ},
      Data b y T m → m ≤ 2 → False) :
    ∃ W : Set (V K), OpenLine K W ∧ W.Nonempty ∧
      ∀ y ∈ W, ∃ c T, Data (a.rescale c) y T 3 := by
  obtain ⟨W,op,ne,work⟩ := data_open a hn hr
  refine ⟨W,op,ne,?_⟩
  intro y hy
  obtain ⟨c,T,m,G⟩ := work y hy
  have hi := cap G
  have lo : 2 < m := Nat.lt_of_not_ge (small G)
  have eq : m = 3 := by omega
  exact ⟨c,T,eq ▸ G⟩

end
end Length39
#print axioms Length39.data_open_three
#print axioms Length39.full_of_all
