module

public import FullRankBound40

@[expose] public section

/-! At the equality product of dimensions four and two, singular
symmetrizers force the entire physical product to miss a row direction. -/
namespace Length39.Three
open Matrix Module MMRank Projection44 Rank38 Square39 Moving39 Rank344 Five39 High39
open High39.Last Length39.Small
noncomputable section
variable {K I : Type*} [Field K] [Fintype I]
variable {a : Square K I} {η f u v : V K} {S : Set (V K)} {n : ℕ}
variable {F G : Maps K} {J : Chart K} {R : Test K} {c : I → Kˣ}


structure TwoFive (a : Square K I) (η : V K) : Prop where
  prep : Prepared a η
  size : Fintype.card I = 39
  pos : 1 ≤ finrank K (fullZ a η)
  big : 2 ≤ finrank K (fullMaps a η)
  two : finrank K (Rank344.D a η) = 2
  five : finrank K (Rank344.E a η) = 5
  free : ProductFree a η

namespace TwoFive
variable [IsAlgClosed K] (A : TwoFive a η)
include A

theorem low (mF : F ∈ fullMaps a η) : finrank K F.range ≤ 2 := by
  have bad := no_invertible A.prep.hη A.free A.two.ge A.five.le A.big mF
  obtain ⟨x,hx,xn⟩ := F.ker.ne_bot_iff.mp (mt LinearMap.ker_eq_bot.mp bad)
  have cap := null_cap A.prep A.size xn
  rw [A.five] at cap
  exact (Submodule.finrank_mono (null_range A.prep.hη mF (u:=x) hx)).trans
    (by omega : finrank K (nullRows a η x) ≤ 2)

theorem same_range (mF : F ∈ fullMaps a η) (mG : G ∈ fullMaps a η)
    (dF : finrank K F.range = 2) (dG : finrank K G.range = 2) :
    F.range = G.range := by
  by_cases h : F.ker ⊓ G.ker = ⊥
  · have cost := Submodule.finrank_sup_add_finrank_inf_eq F.ker G.ker
    rw [h,finrank_bot] at cost
    have d := F.finrank_range_add_finrank_ker
    have e := G.finrank_range_add_finrank_ker
    have four : finrank K (V K) = 4 := by simp [V]
    have c : F.ker ⊔ G.ker = ⊤ := Submodule.eq_top_of_finrank_eq (by omega)
    have sub := joint_range c
    have up := A.low ((fullMaps a η).add_mem mF mG)
    exact (Submodule.eq_of_le_of_finrank_le (le_sup_left.trans sub) (up.trans dF.ge)).trans
      (Submodule.eq_of_le_of_finrank_le (le_sup_right.trans sub) (up.trans dG.ge)).symm
  obtain ⟨x,hx,xn⟩ := (F.ker ⊓ G.ker : Submodule K _).ne_bot_iff.mp h
  have cap := null_cap A.prep A.size xn
  rw [A.five] at cap
  have lim : finrank K (nullRows a η x) ≤ 2 := by omega
  exact (Submodule.eq_of_le_of_finrank_le (null_range A.prep.hη mF (u:=x) hx.1)
    (lim.trans dF.ge)).trans (Submodule.eq_of_le_of_finrank_le (null_range A.prep.hη mG
    (u:=x) hx.2) (lim.trans dG.ge)).symm

theorem two_kernels (mF : F ∈ fullMaps a η) (dF : finrank K F.range = 2) :
    ∃ G ∈ fullMaps a η, G.range = F.range ∧ 3 ≤ finrank K ↥(F.ker ⊔ G.ker : Submodule K _) := by
  have d := F.finrank_range_add_finrank_ker
  rw [show finrank K (V K) = 4 by simp [V]] at d
  obtain ⟨x,hx,xn⟩ := F.ker.ne_bot_iff.mp (Submodule.one_le_finrank_iff.mp (by omega))
  obtain ⟨T,mT,tn⟩ := active_full A.prep A.pos xn
  obtain ⟨t,ht⟩ := (Rank38.finite_drop F T).exists_notMem
  let G := T - t • F
  have mG : G ∈ fullMaps a η := (fullMaps a η).sub_mem mT ((fullMaps a η).smul_mem t mF)
  have dG : finrank K G.range = 2 := le_antisymm (A.low mG) (dF.ge.trans (le_of_not_gt ht))
  have kill : x ∉ G.ker := by
    intro h
    change (T - t • F) x = 0 at h
    rw [LinearMap.sub_apply,LinearMap.smul_apply,LinearMap.mem_ker.mp hx,smul_zero,sub_zero] at h
    exact tn h
  have strict : G.ker < F.ker ⊔ G.ker :=
    lt_of_le_not_ge le_sup_right (fun e => kill (e ((show F.ker ≤ F.ker ⊔ G.ker from le_sup_left) hx)))
  have hi := Submodule.finrank_lt_finrank_of_lt strict
  have g := G.finrank_range_add_finrank_ker
  rw [show finrank K (V K) = 4 by simp [V]] at g
  exact ⟨_,mG,A.same_range mG mF dG dF,by omega⟩

theorem one_extra (X W : Submodule K (V K)) (dx : 3 ≤ finrank K X) (dw : finrank K W = 2)
    (kill : ∀ x ∈ X, W ≤ nullRows a η x) :
    ∃ y : V K, y ≠ 0 ∧ ∀ C ∈ Rank344.Phys a η, C *ᵥ y = 0 := by
  let P := Rank344.Phys a η
  let U : Submodule K (M4 K) := P ⊓ ⨅ w : W, ((mulVecBilin K K).flip w.val).ker
  have sub : U ≤ P := inf_le_left
  have all (C : M4 K) (hc : C ∈ U) (y : V K) (hy : y ∈ W) : C *ᵥ y = 0 :=
    (Submodule.mem_iInf _).mp hc.2 ⟨y,hy⟩
  have top : finrank K P = 5 := (Rank344.dim_phys _ _).trans A.five
  have lo : finrank K X + 1 ≤ finrank K U := by
    apply star_growth A.prep.hη A.free A.two.ge X (Submodule.one_le_finrank_iff.mp (by omega))
    intro d x hx
    refine ⟨matrix_mem _ _ _ _,(Submodule.mem_iInf _).mpr ?_⟩
    intro w
    change Cubic.matrix a η d x *ᵥ w.val = 0
    funext i
    have h : (x ᵥ* Cubic.matrix a η d (Pi.single i 1)) ⬝ᵥ w.val = 0 :=
      kill x hx w.property _ ⟨⟨_,matrix_mem a η d _⟩,rfl⟩
    rwa [Cubic.symmetric _ _ A.prep.hη,← dotProduct_mulVec,single_dotProduct,one_mul] at h
  by_cases eq : P ≤ U
  · obtain ⟨y,hy,yn⟩ := W.ne_bot_iff.mp (Submodule.one_le_finrank_iff.mp (by omega))
    exact ⟨_,yn,fun C hc => all C (eq hc) _ hy⟩
  obtain ⟨C,hc,out⟩ := Set.not_subset.mp eq
  have fill : U ⊔ Submodule.span K {C} = P := by
    apply Submodule.eq_of_le_of_finrank_le (sup_le sub (Submodule.span_le.mpr
      (Set.singleton_subset_iff.mpr hc)))
    rw [Submodule.finrank_sup_span_singleton out]
    exact (show finrank K P ≤ finrank K U + 1 by omega)
  let B := C.mulVecLin.domRestrict W
  have small : B.range ≤ coordinateOrthogonal X := by
    rintro _ ⟨y,rfl⟩ x hx
    change x ⬝ᵥ (C *ᵥ y.val) = 0
    rw [dotProduct_mulVec]
    exact kill x hx y.property _ ⟨⟨C,hc⟩,rfl⟩
  have cap := Submodule.finrank_mono small
  rw [finrank_coordinateOrthogonal,Fintype.card_fin] at cap
  change finrank K B.range ≤ 4 - finrank K X at cap
  have dim := B.finrank_range_add_finrank_ker
  change _ + _ = finrank K W at dim
  obtain ⟨y,hy,yn⟩ := B.ker.ne_bot_iff.mp (Submodule.one_le_finrank_iff.mp (by omega))
  have zero : C *ᵥ y.val = 0 := hy
  refine ⟨y.val,fun e => yn (Subtype.ext e),?_⟩
  intro D hD
  obtain ⟨E,hE,Z,hZ,rfl⟩ := Submodule.mem_sup.mp (fill.ge hD)
  obtain ⟨s,rfl⟩ := Submodule.mem_span_singleton.mp hZ
  rw [add_mulVec,smul_mulVec,zero,smul_zero,add_zero]
  exact all _ hE _ y.property

theorem miss : ∃ y : V K, y ≠ 0 ∧ ∀ C ∈ Rank344.Phys a η, C *ᵥ y = 0 := by
  obtain ⟨F,mF,low⟩ := some_two A.prep A.pos
  have d := le_antisymm (A.low mF) low
  obtain ⟨G,mG,eq,large⟩ := A.two_kernels mF d
  apply A.one_extra _ _ large d
  rintro _ mem y hy _ ⟨C,rfl⟩
  obtain ⟨x,hx,w,hw,rfl⟩ := Submodule.mem_sup.mp mem
  change ((x+w) ᵥ* C.val) ⬝ᵥ y = 0
  rw [add_vecMul,add_dotProduct]
  exact (congrArg₂ (· + ·)
    (null_range A.prep.hη mF (u:=x) hx hy _ (show x ᵥ* C.val ∈ _ from ⟨C,rfl⟩))
    (null_range A.prep.hη mG (u:=w) hw (eq.ge hy) _ (show w ᵥ* C.val ∈ _ from ⟨C,rfl⟩))).trans
      (zero_add _)

end TwoFive
end
end Length39.Three
#print axioms Length39.Three.TwoFive.miss
