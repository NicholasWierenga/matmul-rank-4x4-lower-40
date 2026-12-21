module

public import CyclicEndpoint40
public import WordDerivation40
public import EndpointScale40
public import DataOnOpen40

@[expose] public section

/-!
# No rank-one projected family at a small second conductor

Apply the cyclic lift to a hypothetical rank-one family. The distinguished
column is free to move while keeping the coefficients and center fixed.
The resulting two-row lower bound contradicts the five-dimensional bound
on the full response space.
-/
namespace Length39.Three
open Matrix Module MMRank Projection44 Rank38 Square39 Moving39 Rank344 Five39 High39
noncomputable section
variable {K I : Type*} [Field K] [Fintype I]
variable {a : Square K I} {η f : V K} {J : Chart K} {R : Test K} {n : ℕ}

def DenseGood (a : Square K I) (η : V K) (S : Set (V K)) (n : ℕ) : Prop :=
  ∀ T : Set (V K), OpenLine K T → T.Nonempty →
    ∃ f ∈ S ∩ T, ∃ c J R, Small.Good (a.rescale c) η J R f n ∧ no_plane (a.rescale c) η J

variable [CharZero K] [IsAlgClosed K]

theorem no_plane_at (rect : RectBound K 3 33)
    {c e : I → Kˣ} (G : Small.Good ((a.rescale c).rescale e) η J R f n)
    (small : n ≤ 3) (fn : f ≠ 0) (hη : FreeOver (entries a.rotate.rotate) η)
    (hf : FreeOver (entries a.rotate.rotate ∪ Set.range η) f)
    (hz : finrank K (fullZ a.rotate.rotate f) ≤ 3)
    (cap : finrank K (planeValues a.rotate.rotate f) ≤ 5) :
    no_plane ((a.rescale c).rescale e) η J := by
  let b := (a.rescale c).rescale e
  intro d hd
  by_contra! tooSmall
  have hdim := (Y b η J d).finrank_range_add_finrank_ker
  rw [show finrank K (P3 K) = 3 by simp [P3]] at hdim
  change finrank K (Y b η J d).range < 2 at tooSmall
  obtain ⟨u,hu,v,hv,ind⟩ := independent_in _ (by omega : 2 ≤ finrank K (Y b η J d).ker)
  obtain ⟨z,s,t,hs,ht⟩ := rotate_endpoint rect G.rd G.size (G.dim.le.trans small)
    hd fn G.ker ind (congrArg Subtype.val (LinearMap.mem_ker.mp hu))
      (congrArg Subtype.val (LinearMap.mem_ker.mp hv))
  obtain ⟨z',hz'⟩ := unscale_rotated (a.rescale c) f e fn z
  obtain ⟨w,hw⟩ := unscale_rotated a f c fn z'
  have move := movable_of_free fn hη hf
    ((hw s).trans ((hz' s).trans hs)) ((hw t).trans ((hz' t).trans ht))
  have xy : FreePair (u ᵥ* J) (v ᵥ* J) := by
    intro r q h
    have eq : r • u + q • v = 0 := by
      apply rows_inj J R G.rd.core.hR
      rw [map_zero,map_add,map_smul,map_smul]
      exact h
    exact ⟨by by_contra nr; exact ind.combo _ _ (Or.inl nr) eq,
      by by_contra nq; exact ind.combo _ _ (Or.inr nq) eq⟩
  have h6 := double_lower move hz G.rd.core.hη xy
    ((hw s).trans ((hz' s).trans hs)) ((hw t).trans ((hz' t).trans ht))
  exact (by decide : ¬ (6 : ℕ) ≤ 5) (h6.trans cap)

variable [Uncountable K]
theorem dense_good (rect : RectBound K 3 33) (bound : FullAtMost K I 3)
    (hn : a.toCoefficients.NonzeroTerms)
    (hη : FreeOver (entries a.rotate.rotate) η)
    {c : I → Kˣ} {S : Set (V K)} (A : Data (a.rescale c) η S n) (small : n ≤ 3) :
    DenseGood (a.rescale c) η S n := by
  intro T op ne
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
  obtain ⟨f,⟨⟨⟨⟨hs,ht⟩,hu⟩,hd⟩,hw,hno⟩,hf⟩ := free_open (entries b ∪ Set.range η)
    ((entries_finite b).union (Set.finite_range η)) _ (od'.inter (wide.inter norm)) ne'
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
  exact ⟨f,⟨hs,ht⟩,e,J,R,good,no_plane_at rect good small fn hη hf (sz _ hu) cap⟩

theorem pick_plane_free (rect : RectBound K 3 33) (bound : FullAtMost K I 3)
    (hn : a.toCoefficients.NonzeroTerms) (small : n ≤ 3)
    (chart : ∃ W : Set (V K), OpenLine K W ∧ W.Nonempty ∧
      ∀ y ∈ W, ∃ c T, Data (a.rescale c) y T n) :
    ∃ η c S, Data (a.rescale c) η S n ∧ DenseGood (a.rescale c) η S n := by
  obtain ⟨W,op,ne,h⟩ := chart
  obtain ⟨η,hw,hη⟩ := free_open _ (entries_finite a.rotate.rotate) W op ne
  obtain ⟨c,S,A⟩ := h η hw
  exact ⟨η,c,S,A,dense_good rect bound hn hη A small⟩

end
end Length39.Three

#print axioms Length39.Three.pick_plane_free
