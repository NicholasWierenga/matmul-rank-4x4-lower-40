module

public import LowEval40

@[expose] public section

/-! A choice of low charts whose derivatives can be prescribed relative
to any fixed finite set of constants. -/
namespace Length39.Three
open Matrix Module MMRank Projection44 Rank38 Square39 Moving39 Rank344 Five39 High39
noncomputable section
variable {K I : Type*} [Field K] [Fintype I] [CharZero K] [IsAlgClosed K]
variable {a : Square K I} {η f : V K} {J : Chart K} {R : Test K} {n : ℕ}

omit [IsAlgClosed K] in
theorem FreeOver.sub {C D : Set K} (h : FreeOver C f) (le : D ⊆ C) : FreeOver D f := by
  intro v
  obtain ⟨δ,fix,hv⟩ := h v
  exact ⟨δ,fun x hx => fix _ (le hx),hv⟩

def FreeGood (a : Square K I) (η : V K) (S : Set (V K)) (n : ℕ) : Prop :=
  ∀ C : Set K, C.Finite → ∀ T : Set (V K), OpenLine K T → T.Nonempty →
    ∃ f ∈ S ∩ T, FreeOver C f ∧
      ∃ c J R, Small.Good (a.rescale c) η J R f n ∧ no_plane (a.rescale c) η J

variable [Uncountable K]
theorem free_good (rect : RectBound K 3 33) (bound : FullAtMost K I 3)
    (hn : a.toCoefficients.NonzeroTerms)
    (hη : FreeOver (entries a.rotate.rotate) η)
    {c : I → Kˣ} {S : Set (V K)} (A : Data (a.rescale c) η S n) (small : n ≤ 3) :
    FreeGood (a.rescale c) η S n := by
  intro C fin T op ne
  let b := a.rotate.rotate
  have nz : b.toCoefficients.NonzeroTerms := fun i =>
    ⟨(hn i).2.2,(hn i).1,(hn i).2.1⟩
  obtain ⟨U,ou,nu,sz⟩ := bound b nz
  obtain ⟨D,od,nd,dat⟩ := data_open b nz A.size
  have openST := A.win.line.inter op
  have neST := meet_open S T A.win.line op A.win.live ne
  have ou' := openST.inter ou
  have nu' := meet_open _ _ openST ou neST nu
  have od' := ou'.inter od
  have nd' := meet_open _ _ ou' od nu' nd
  have wide := Small.wideRows_open (a.rescale c) η
  have norm := Small.normal_open (a.rescale c) η
  have ne' := meet_open _ _ od' (wide.inter norm) nd'
    (meet_open _ _ wide norm (Small.wideRows_live A.win.prep) (Small.normal_live A))
  obtain ⟨f,⟨⟨⟨⟨hs,ht⟩,hu⟩,hd⟩,hw,hno⟩,hf⟩ := Three.free_open ((entries b ∪ Set.range η) ∪ C)
    (((entries_finite b).union (Set.finite_range η)).union fin) _ (od'.inter (wide.inter norm)) ne'
  obtain ⟨fn,e,J,R,hker,rd,safe⟩ := A.win.center f hs
  obtain ⟨c',D',m,B⟩ := dat f hd
  have cap := (response_scale b f c' fn).trans (full_five B.win.prep B.size)
  have good : Small.Good ((a.rescale c).rescale e) η J R f n := by
    refine ⟨rd,A.size,hker,(projected_dimension _ _ _ _ _ _ rd fn).trans
      (A.win.dim _ hs),safe,?_,?_⟩
    · unfold Small.wideRows Small.nullTests
      rw [Small.space_rescale]
      exact hw
    unfold Small.regularNormal
    rw [Small.phys_scale]
    exact hno
  exact ⟨f,⟨hs,ht⟩,FreeOver.sub hf Set.subset_union_right,e,J,R,good,no_plane_at rect good small fn hη (FreeOver.sub hf Set.subset_union_left) (sz _ hu) cap⟩

end
end Length39.Three

namespace Length39.Small
open Matrix Module MMRank Projection44 Rank38 Square39 Moving39 High39 Three SixLimit
noncomputable section
variable {K I : Type*} [Field K] [Fintype I] [CharZero K] [IsAlgClosed K]
variable {a : Square K I} {η f : V K} {J : Chart K} {R : Test K}
variable {c : I → Kˣ} {S : Set (V K)}

def FreeLow (a : Square K I) (η : V K) (S : Set (V K)) : Prop :=
  ∀ C : Set K, C.Finite → ∀ T : Set (V K), OpenLine K T → T.Nonempty →
    ∃ f ∈ S ∩ T, FreeOver C f ∧ ∃ c J R, Low (a.rescale c) η J R f

variable [Uncountable K]

theorem free_low (rect : RectBound K 3 33) (bound : FullAtMost K I 3)
    (hn : a.toCoefficients.NonzeroTerms)
    (hη : Three.FreeOver (Three.entries a.rotate.rotate) η)
    {c : I → Kˣ} (A : Data (a.rescale c) η S 2) (gen : Polar.Generic (a.rescale c) η) :
    FreeLow (a.rescale c) η S := by
  let b := a.rescale c
  have dense := dense_good rect bound hn hη A (by decide)
  obtain ⟨_,_,e,_,_,G⟩ := dense_low A rect gen dense S A.win.line A.win.live
  have full : finrank K (Rank344.D b η) ≤ 1 := by
    rw [← first_dim_scale b η e]
    exact G.full
  obtain ⟨L,oL,nL,_,mapSize⟩ := two_maps A rect
  intro C fin T opT neT
  obtain ⟨W,op,ne,mx⟩ := maximal_charts b η
  obtain ⟨U,u,nu,max⟩ := choose_joint (Full.space b η)
  obtain ⟨g,⟨hs,⟨hw,hu⟩,ht,hl⟩,fr,d,J,R,F,loss⟩ :=
    free_good rect bound hn hη A (by decide) C fin ((W ∩ U) ∩ (T ∩ L))
      ((op.inter u).inter (opT.inter oL))
      (meet_open _ _ (op.inter u) (opT.inter oL) (meet_open W U op u ne nu) (meet_open T L opT oL neT nL))
  have P : Refined (b.rescale d) η J R g 2 := by
    refine ⟨⟨F,A.thin,(mx g hw J R F.ker F.rd.core.hR).rescale d,
      (A.win.center g hs).1,loss⟩,?_,Five39.max_rescale b η A.max d⟩
    rw [space_rescale]
    exact max g hu J R F.ker F.rd.core.hR
  obtain ⟨four,_,cost,_⟩ := two_profile A rect gen P
  have small : finrank K (M3 (b.rescale d) η J * B0 (b.rescale d) η) ≤ 20 :=
    cost.trans (Nat.add_le_add_left full 19)
  have low : finrank K (Rank344.D (b.rescale d) η) ≤ 1 := by rw [first_dim_scale];exact full
  have five := ((P.four rect (by decide) four).2.2.1 (low.trans (by decide))).2 small
  exact ⟨g,⟨hs,ht⟩,fr,d,J,R,P,low,small,four,five,(mapSize _ hl).trans
    (Submodule.finrank_mono (Single.columns_lift _ _ _ _))⟩

end
end Length39.Small
#print axioms Length39.Small.free_low
