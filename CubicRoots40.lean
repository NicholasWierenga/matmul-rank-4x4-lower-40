module

public import CubicEight40

@[expose] public section

/-! At a common root of the quintic and the extra relation,
evaluation gives a scalar direction on both four-spaces. -/
namespace Length39.Small.Pin
open Matrix Module MMRank Projection44 Polynomial Forms Rank38 Square39 Moving39 High39
open High39.Last
noncomputable section
variable {K I : Type*} [Field K] [Fintype I]
variable {a : Square K I} {η : V K} {S : Set (V K)} {f v : V K}

variable {g q : K[X]}


omit [Fintype I] in
theorem rank_add {U W : Submodule K K[X]} [FiniteDimensional K U]
    (L : K[X] →ₗ[K] V K) (sub : W ≤ U) (kill : W ≤ L.ker) :
    finrank K (U.map L) + finrank K W ≤ finrank K U := by
  let F := L.domRestrict U
  have inc : W ≤ F.ker.map U.subtype := fun x hx => ⟨⟨x,sub hx⟩,kill hx,rfl⟩
  have lo := Submodule.finrank_mono inc
  rw [Submodule.finrank_map_subtype_eq] at lo
  have eq := F.finrank_range_add_finrank_ker
  rw [LinearMap.range_domRestrict] at eq
  exact (Nat.add_le_add_left lo _).trans_eq eq

namespace Model5
variable [IsAlgClosed K] (A : Model5 a η S g q)
include A

omit [IsAlgClosed K] in
theorem argument (p : K[X]) (hp : p ∈ H K 3) :
    ∃ u : V K, A.cubics u = p := by
  exact ⟨A.model.P.symm ⟨_,hp⟩,congrArg Subtype.val (A.model.P.apply_symm_apply _)⟩

omit [IsAlgClosed K] in
theorem row_annihilator {p : K[X]} (good : p.natDegree = 2) (pn : p ≠ 0) (dv : p ∣ g) :
    ∃ y : V K, y ≠ 0 ∧ ∀ z ∈ piece p 5, y ⬝ᵥ A.model.L z = 0 := by
  obtain ⟨r,er⟩ := dv
  have rn : r ≠ 0 := fun e => A.mon.ne_zero (by rw [er,e,mul_zero])
  have dr := A.deg
  rw [er,natDegree_mul pn rn,good] at dr
  have hr : r ∈ H K 3 := hom.mpr (by omega)
  have sub : piece g 2 ≤ piece p 5 := by
    rintro _ ⟨w,hw,rfl⟩
    exact ⟨r*w,Forms.mul (n:=3) (m:=2) hr hw,by change p*(r*w)=g*w;rw [er,mul_assoc]⟩
  have price := rank_add A.model.L sub (A.divisible.trans inf_le_left)
  rw [piece_dim pn,piece_dim A.mon.ne_zero] at price
  let Y := (piece p 5).map A.model.L
  have hi : finrank K Y ≤ 3 := by unfold Y;omega
  have ne : coordinateOrthogonal Y ≠ ⊥ := Submodule.one_le_finrank_iff.mp
    (by rw [finrank_coordinateOrthogonal,Fintype.card_fin];exact (show ∀ m : ℕ,m ≤ 3 → 1 ≤ 4-m by omega) _ hi)
  obtain ⟨y,hy,yn⟩ := (Submodule.ne_bot_iff _).mp ne
  exact ⟨y,yn,fun z hz => (dotProduct_comm _ _).trans (hy _ ⟨_,hz,rfl⟩)⟩

theorem root_read (s : K) (gs : eval s g = 0) (qs : eval s q = 0) :
    ∃ (f x : V K), f ≠ 0 ∧ x ≠ 0 ∧
      (∀ u, f ⬝ᵥ u = eval s (A.cubics u)) ∧
      ∀ y ∈ H K 7, x ⬝ᵥ A.model.L y = eval s y := by
  let F := (leval s).comp A.cubics
  let f := (dotProductEquiv K (Fin 4)).symm F
  have fe (u : V K) : f ⬝ᵥ u = eval s (A.cubics u) :=
    DFunLike.congr_fun ((dotProductEquiv K (Fin 4)).apply_symm_apply F) u
  have inc : (A.model.L.domRestrict (H K 7)).ker ≤ ((leval s).domRestrict (H K 7)).ker := by
    intro y hy
    have h : y.val ∈ A.U := ⟨hy,y.property⟩
    obtain ⟨_,⟨z,_,rfl⟩,_,hw,e⟩ := Submodule.mem_sup.mp (A.only.le h)
    obtain ⟨c,rfl⟩ := Submodule.mem_span_singleton.mp hw
    change eval s y.val = 0
    change g*z+c • q = y.val at e
    rw [← e,eval_add,eval_mul,eval_smul,gs,qs,zero_mul,smul_zero,add_zero]
  obtain ⟨L,hL⟩ := factor _ _ inc
  let x := (dotProductEquiv K (Fin 4)).symm L
  have xe (y) (hy : y ∈ H K 7) : x ⬝ᵥ A.model.L y = eval s y :=
    (DFunLike.congr_fun ((dotProductEquiv K (Fin 4)).apply_symm_apply L)
      (A.model.L y)).trans (hL ⟨y,hy⟩)
  refine ⟨f,x,?_,?_,fe,xe⟩
  · intro h
    have e := fe A.oneVec
    rw [A.one,eval_one,h,zero_dotProduct] at e
    exact zero_ne_one e
  intro h
  have e := xe 1 (hom.mpr (by simp))
  rw [eval_one,h,zero_dotProduct] at e
  exact zero_ne_one e

theorem root_small (s : K) {x : V K} (fn : f ≠ 0) (xn : x ≠ 0)
    (fe : ∀ u, f ⬝ᵥ u = eval s (A.cubics u))
    (xe : ∀ y ∈ H K 7, x ⬝ᵥ A.model.L y = eval s y) :
    finrank K ((active a η).map (pick f)) ≤ 2 := by
  apply kills A fn xn
  intro u hu C hc
  obtain ⟨b,hb⟩ := A.model.C.surjective ⟨C,hc⟩
  rw [← show (A.model.C b).val = C from congrArg Subtype.val hb,A.model.read,
    xe _ (Forms.mul (n:=3) (m:=4) (A.model.P u).property b.property),eval_mul,
    show eval s (A.model.P u).val = 0 from (fe u).symm.trans hu,zero_mul]

omit [IsAlgClosed K] in
theorem off_pair (s : K) {p : K[X]} (good : p.natDegree = 2) (dv : p ∣ g)
    (live : eval s p ≠ 0) (fe : ∀ u, f ⬝ᵥ u = eval s (A.cubics u)) :
    3 ≤ finrank K ((active a η).map (pick f)) := by
  have pn : p ≠ 0 := fun e => live (by rw [e,eval_zero])
  obtain ⟨u,hu⟩ := A.argument p (hom.mpr (by omega))
  obtain ⟨v,hv⟩ := A.argument (X*p) (xm (hom.mpr good.le))
  have out : v ∉ Submodule.span K {u} := by
    rintro h
    obtain ⟨c,rfl⟩ := Submodule.mem_span_singleton.mp h
    rw [map_smul,hu] at hv
    exact x_not_eigen pn c hv.symm
  obtain ⟨y,yn,hide⟩ := A.row_annihilator good pn dv
  apply all_pulses (u:=u) (by rw [fe,hu];exact live) out yn A.base.win.prep
  have both (t : V K) (ht : A.cubics t ∈ piece p 1) :
      ∀ C ∈ Rank344.Phys a η, y ⬝ᵥ (t ᵥ* C) = 0 := by
    intro C hc
    obtain ⟨b,hb⟩ := A.model.C.surjective ⟨C,hc⟩
    rw [← show (A.model.C b).val = C from congrArg Subtype.val hb,A.model.read]
    exact hide _ (Forms.combine (m:=1) (n:=4) ht b.property)
  intro h
  exact Pin.pure (both u (by rw [hu];exact piece_self _))
    (both v (by rw [hv,mul_comm];exact ⟨X,hom.mpr (by simp),rfl⟩)) h


end Model5

end
end Length39.Small.Pin
#print axioms Length39.Small.Pin.Model5.off_pair
