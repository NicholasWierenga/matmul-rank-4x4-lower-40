module

public import NoTwoStar40

@[expose] public section

/-! The remaining positive full conductor cases have only one full
first-conductor direction. At the numerical boundary the
product has dimension twenty-one on generic charts. -/
namespace Length39.Three
open Matrix Module MMRank Projection44 Rank38 Square39 Moving39 Rank344 Five39 High39
open High39.Last Length39.Small
noncomputable section
variable {K I : Type*} [Field K] [Fintype I]
variable {a : Square K I} {η f u v : V K} {S : Set (V K)} {n : ℕ}
variable {F G : Maps K} {J : Chart K} {R : Test K} {c : I → Kˣ}


theorem unscale_maps (a : Square K I) (η : V K) (hn : η ≠ 0) (c : I → Kˣ) :
    fullMaps (a.rescale c) η ≤ fullMaps a η := by
  apply Submodule.span_le.mpr
  rintro _ ⟨z,hz,y,rfl⟩
  obtain ⟨x,rfl⟩ := (coordinateScale c).surjective z
  have hx : x ∈ fullZ a η := by
    apply (fullZ_iff a η hn x).mpr
    intro v
    rw [← rescale_product a η c v]
    exact (fullZ_iff _ _ hn _).mp hz v
  have eq : High39.Last.column (a.rescale c) η (coordinateScale c x) y =
      High39.Last.column a η x y := by
    apply LinearMap.ext
    intro v
    have b : realize (a.rescale c) η ⟨_,hz⟩ v = realize a η ⟨x,hx⟩ v :=
      a.beta_injective ((beta_realize _ _ ⟨_,hz⟩ v).trans
        ((rescale_product a η c v x).trans (beta_realize a η ⟨x,hx⟩ v).symm))
    change realize (a.rescale c) η ⟨_,hz⟩ v *ᵥ y = realize a η ⟨x,hx⟩ v *ᵥ y
    rw [b]
  change High39.Last.column (a.rescale c) η (coordinateScale c x) y ∈ fullMaps a η
  rw [eq]
  exact full_in hx y

structure RichCase (a : Square K I) (η : V K) (S : Set (V K)) : Prop where
  data : Data a η S 3
  pos : 1 ≤ finrank K (fullZ a η)
  dim : finrank K (fullZ a η) ≤ 3
  count : finrank K (fullZ a η) + 4 ≤ 3 * finrank K (fullMaps a η)
  dense : Often (fun f => f ∈ S ∧ Rich a η f)

variable [CharZero K] [IsAlgClosed K]

theorem to_rich (A : Data a η S 3) (rect : RectBound K 3 33) (gen : Polar.Generic a η)
    (dense : DenseGood a η S 3) (pos : 1 ≤ finrank K (fullZ a η)) :
    RichCase a η S := by
  obtain ⟨f,hf,c,J,R,G⟩ := choose_refined A dense
  have eq := full_dim_rescale a η A.win.prep.hη c
  have small := Length39.Small.no_five rect A gen (by decide) G
  have hi := full_count rect G.rd G.size small (pos.trans_eq eq.symm)
  rw [eq] at hi
  have count := hi.trans (Nat.mul_le_mul_left _ (Submodule.finrank_mono
    (unscale_maps a η A.win.prep.hη c)))
  have dim := (Submodule.finrank_mono (to_atZ a η f)).trans_eq (A.win.dim _ hf)
  exact ⟨A,pos,dim,count,rich_charts A dense pos count⟩

omit [CharZero K] [IsAlgClosed K] in
theorem RichCase.big (A : RichCase a η S) : 2 ≤ finrank K (fullMaps a η) := by
  have h := A.pos
  have e := A.count
  omega

theorem RichCase.at_most_one (A : RichCase a η S)
    (rect : RectBound K 3 33) : finrank K (Rank344.D a η) ≤ 1 := by
  by_contra! hi
  obtain ⟨f,_,high,c,J,R,G⟩ := A.dense.get
  have eq := first_dim_scale a η c
  have lo := G.star_projection rect (hi.trans_eq eq.symm)
  have up := (column_limits rect G.fn G.toGood high).1
  have d : finrank K (Rank344.D a η) = 2 := by omega
  have e : finrank K (Rank344.E a η) = 5 := by
    have low := (first_cap rect G.rd G.size).2.2.2 (eq.trans d)
    rw [star_scale,LinearEquiv.finrank_map_eq] at low
    exact le_antisymm (full_at_most_five A.data.win.prep A.data.size A.pos A.big) low
  have t : TwoFive a η := ⟨A.data.win.prep,A.data.size,A.pos,A.big,d,e,product_free rect G d e⟩
  exact t.contra rect A.dense

structure Boundary (a : Square K I) (η : V K) (S : Set (V K)) : Prop extends RichCase a η S where
  one : finrank K (Rank344.D a η) = 1
  tight : Often (fun f => f ∈ S ∧ 3 ≤ finrank K (projectedMaps a η f) ∧
    ∃ c J R, Refined (a.rescale c) η J R f 3 ∧
      finrank K (M3 (a.rescale c) η J * B0 (a.rescale c) η) = 21 ∧
      finrank K (D3 (a.rescale c) η J) = 3 ∧ finrank K (projected (a.rescale c) η J) ≤ 5)

theorem to_boundary (A : RichCase a η S) (rect : RectBound K 3 33)
    (regular : RegularCase a η S → False) : Boundary a η S := by
  have one := A.at_most_one rect
  have keep : Often (fun f => f ∈ S ∧ 3 ≤ finrank K (projectedMaps a η f) ∧
      ∃ c J R, Refined (a.rescale c) η J R f 3 ∧
        finrank K (M3 (a.rescale c) η J * B0 (a.rescale c) η) = 21 ∧
        finrank K (D3 (a.rescale c) η J) = 3 ∧ finrank K (projected (a.rescale c) η J) ≤ 5) := by
    intro U op ne
    by_contra bad
    apply regular
    apply regular_of_short rect A.data A.pos A.dim A.count
    intro T t l
    obtain ⟨f,⟨hf,ht⟩,hs,high,c,J,R,G⟩ := A.dense _ (op.inter t) (meet_open _ _ op t ne l)
    have low := (projected_budget G.rd.core G.size).1
    rw [G.dim] at low
    have est := extra_product G.rd.core G.size
    have ds := first_dim_scale a η c
    refine ⟨_,ht,hs,high,c,J,R,G.toGood,G.loss,?_,ds.le.trans one⟩
    by_contra! large
    exact bad ⟨f,hf,hs,high,c,J,R,G,by omega,by omega,(column_limits rect G.fn G.toGood high).1⟩
  obtain ⟨_,_,_,c,_,_,G,b,d,_⟩ := keep.get
  have h := extra_product G.rd.core G.size
  rw [first_dim_scale] at h
  exact ⟨A,by omega,keep⟩

end
end Length39.Three
#print axioms Length39.Three.to_boundary
