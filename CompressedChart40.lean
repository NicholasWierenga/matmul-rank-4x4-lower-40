module

public import ReadChart40
public import StripLimits40

@[expose] public section

/-! A six-dimensional space filling each row needs more than two
extra dimensions to accommodate a moving restriction kernel. -/
namespace Length39.Small
open Matrix Module MMRank Projection44 Rank38 Square39 Moving39 High39
noncomputable section
variable {K : Type*} [Field K]
section
variable {X : Type*} [AddCommGroup X] [Module K X] [FiniteDimensional K X]

theorem compress_two (W T : Submodule K X) (cap : finrank K W ≤ 32)
    (low : 30 ≤ finrank K ↥(W ⊓ T : Submodule K X))
    (L : P3 K →ₗ[K] X) (into : ∀ l, L l ∈ W) :
    (∃ l : P3 K, l ≠ 0 ∧ L l ∈ T) ∧
    (finrank K (T.mkQ.comp L).ker ≤ 1 → ∀ Q ∈ W, ∃ l, Q - L l ∈ T) := by
  let F := T.mkQ.domRestrict W
  have eq : F.ker.map W.subtype = W ⊓ T := by
    ext x
    constructor
    · rintro ⟨w,h,rfl⟩
      exact ⟨w.property,(Submodule.Quotient.mk_eq_zero T).mp h⟩
    rintro ⟨hw,ht⟩
    exact ⟨⟨x,hw⟩,(Submodule.Quotient.mk_eq_zero T).mpr ht,rfl⟩
  rw [← eq,Submodule.finrank_map_subtype_eq] at low
  have d := F.finrank_range_add_finrank_ker
  let g := T.mkQ.comp L
  have sub : g.range ≤ F.range := by
    rintro _ ⟨l,rfl⟩
    exact ⟨⟨L l,into l⟩,rfl⟩
  have b := Submodule.finrank_mono sub
  have u := g.finrank_range_add_finrank_ker
  rw [show finrank K (P3 K) = 3 by simp [P3]] at u
  refine ⟨?_,?_⟩
  · obtain ⟨l,hl,ln⟩ := g.ker.ne_bot_iff.mp (Submodule.one_le_finrank_iff.mp (by omega))
    exact ⟨l,ln,(Submodule.Quotient.mk_eq_zero T).mp hl⟩
  intro small Q hQ
  change finrank K g.ker ≤ 1 at small
  have same := Submodule.eq_of_le_of_finrank_le sub (by omega)
  obtain ⟨l,hl⟩ := same.ge (show T.mkQ Q ∈ F.range from ⟨⟨Q,hQ⟩,rfl⟩)
  refine ⟨l,(Submodule.Quotient.mk_eq_zero T).mp ?_⟩
  change T.mkQ (Q-L l) = 0
  rw [map_sub,show T.mkQ (L l) = T.mkQ Q from hl,sub_self]
end

variable {I : Type*} [Fintype I]
variable {a : Square K I} {η : V K} {J : Chart K} {R : Test K}

theorem label_ne (one : (1 : I → K) ∈ M3 a η J) (i : I) :
    evaluatedAt a η J i ≠ 0 := by
  obtain ⟨u,hu⟩ := one
  intro h
  have e := congrFun hu i
  rw [value,← dotProduct_mulVec,show J *ᵥ pts a η i = 0 from h,dotProduct_zero] at e
  exact zero_ne_one e

theorem strip_plane (p : V K) (pn : p ≠ 0) (A : M4 K)
    (small : finrank K ((coordinateHyperplane p).map A.vecMulLinear) ≤ 1)
    (z : V K) (hz : z ∈ coordinateHyperplane p) (zn : z ᵥ* A ≠ 0) :
    ∃ U : Submodule K (V K), finrank K U = 2 ∧ U ≤ coordinateHyperplane p ∧
      ∀ t ∈ U, t ᵥ* A = 0 := by
  let F := coordinateHyperplane p
  let g := A.vecMulLinear.domRestrict F
  have hi : finrank K g.range ≤ 1 := by
    unfold g
    rw [LinearMap.range_domRestrict]
    exact small
  have lo : 1 ≤ finrank K g.range :=
    Submodule.one_le_finrank_iff.mpr (Submodule.ne_bot_iff _ |>.mpr
      ⟨z ᵥ* A,⟨⟨z,hz⟩,rfl⟩,zn⟩)
  have d : finrank K g.range + finrank K g.ker = finrank K F := g.finrank_range_add_finrank_ker
  have h : finrank K F + 1 = 4 := hyper_dim p pn
  refine ⟨g.ker.map F.subtype,?_,?_,?_⟩
  · have hk : finrank K g.ker = 2 := by omega
    exact (Submodule.finrank_map_subtype_eq F g.ker).trans hk
  · rintro _ ⟨x,_,rfl⟩
    exact x.property
  rintro _ ⟨x,hx,rfl⟩
  exact hx

theorem no_motion [IsAlgClosed K] (fr : Frame a η J R) (thin : Thin a η)
    (H : Submodule K (Chart K)) (dh : finrank K H = 6) (full : fills H)
    (into : ∀ C ∈ H, ∀ θ : V K, separableMap matrixTracePairing θ C ∈ restricted a η J)
    (cap : finrank K (restricted a η J) ≤ 32)
    (L : P3 K →ₗ[K] Rank38.PhysMap K) (land : ∀ l, L l ∈ restricted a η J)
    (A : M4 K) (read : ∀ l z, readChart z (L l) = vecMulVec l (z ᵥ* A)) :
    ∀ z ∈ coordinateHyperplane η, z ᵥ* A = 0 := by
  have low := carried_lower fr H into
  rw [dh] at low
  let T := carried η H
  obtain ⟨⟨l,ln,hl⟩,cover⟩ := compress_two (X:=Rank38.PhysMap K)
    (restricted a η J) T cap low L land
  have small : (coordinateHyperplane η).map A.vecMulLinear ≤ rowStrip H l := by
    rintro _ ⟨y,hy,rfl⟩
    have h := carried_read H hl y hy
    rw [read] at h
    exact h
  intro z hz
  by_contra zn
  have sub : (T.mkQ.comp L).ker ≤ colStrip H (z ᵥ* A) := by
    intro v hv
    have h := carried_read H ((Submodule.Quotient.mk_eq_zero T).mp hv) z hz
    rw [read] at h
    exact h
  have sur := cover ((Submodule.finrank_mono sub).trans (colStrip_dim H dh full _ zn))
  obtain ⟨U,du,le,kill⟩ := strip_plane η fr.hη A
    ((Submodule.finrank_mono small).trans (rowStrip_dim H dh full _ ln)) z hz zn
  apply thin U du le
  intro i
  obtain ⟨w,hw⟩ := sur _ (Rank38.member a η J i)
  have image : U.map (a.V i).vecMulLinear ≤ rowStrip H (evaluatedAt a η J i) := by
    rintro _ ⟨t,ht,rfl⟩
    have h := carried_read H hw t (le ht)
    rw [map_sub,read_generator,read,kill t ht,show vecMulVec w (0 : V K) = 0 by ext; simp [vecMulVec_apply],sub_zero] at h
    exact h
  have lim := (Submodule.finrank_mono image).trans
    (rowStrip_dim H dh full _ (label_ne fr.h1 i))
  rw [← LinearMap.range_domRestrict] at lim
  let R := (a.V i).vecMulLinear.domRestrict U
  have eq : finrank K R.range + finrank K R.ker = finrank K U := R.finrank_range_add_finrank_ker
  change finrank K R.range ≤ 1 at lim
  obtain ⟨x,hx,xn⟩ := R.ker.ne_bot_iff.mp (Submodule.one_le_finrank_iff.mp (by omega))
  exact Submodule.ne_bot_iff _ |>.mpr ⟨x.val,⟨x.property,hx⟩,fun e => xn (Subtype.ext e)⟩

end
end Length39.Small

#print axioms Length39.Small.no_motion


