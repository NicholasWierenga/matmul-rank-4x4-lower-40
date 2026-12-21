module

public import LowInjection40
public import LowComm40
public import LiftSix40
public import LowLoss40
public import StrongLow40
public import LowLift40

@[expose] public section

namespace Length39.Small.Loss
open Matrix Module MMRank Projection44 Rank38 Square39 Moving39 Rank344 Five39 High39 SixLimit
noncomputable section
variable {K : Type*} [Field K]
variable {C : Submodule K (M4 K)} {J : Chart K} {R : Test K} {f : V K}
variable {D E : ColMap K} {H : Submodule K (Chart K)} {p u v : P3 K}

theorem span_pair {X : Type*} [AddCommGroup X] [Module K X] [FiniteDimensional K X] {x y : X} (xn : x ≠ 0)
    (out : y ∉ Submodule.span K {x}) :
    finrank K (Submodule.span K {x,y}) = 2 := by
  rw [show ({x,y} : Set X) = {x} ∪ {y} by ext z; simp [or_comm],
    Submodule.span_union,Submodule.finrank_sup_span_singleton out,finrank_span_singleton xn]

theorem avoid {X : Type*} [AddCommGroup X] [Module K X] {W : Submodule K X} {x : X}
    (dim : 2 ≤ finrank K W) (xn : x ≠ 0) [FiniteDimensional K X] :
    ∃ y ∈ W, y ∉ Submodule.span K {x} := by
  apply Set.not_subset.mp
  intro h
  have b := dim.trans (Submodule.finrank_mono (show W ≤ Submodule.span K {x} from h))
  rw [finrank_span_singleton xn] at b
  contradiction

variable (hi : ∀ u : P3 K, u ≠ 0 → 3 ≤ finrank K ((Rank38.rowEval u).domRestrict H).range)
    (onto : Function.Surjective ((Rank38.rowEval p).domRestrict H))

include onto in
theorem point_independent (d : D ∈ sym H) (e : E ∈ sym H)
    (dn : D ≠ 0) (en : E ∉ Submodule.span K {D}) :
    D p ≠ 0 ∧ E p ∉ Submodule.span K {D p} := by
  refine ⟨fun z => dn (Plane.unique_eval d z onto),?_⟩
  intro h
  obtain ⟨t,ht⟩ := Submodule.mem_span_singleton.mp h
  have z := Plane.unique_eval ((sym H).sub_mem ((sym H).smul_mem t d) e)
    (show (t • D - E) p = 0 from sub_eq_zero.mpr ht) onto
  exact en (Submodule.mem_span_singleton.mpr ⟨t,sub_eq_zero.mp z⟩)

theorem member [IsAlgClosed K] (W : Submodule K (ColMap K)) (dw : finrank K W = 2)
    (pn : p ≠ 0) (L : Submodule K (V K)) (dl : finrank K L = 2) :
    ∃ D ∈ W, D ≠ 0 ∧ ∃ u : P3 K, u ∉ Submodule.span K {p} ∧ D u ∈ L := by
  obtain ⟨P,hP⟩ := (Submodule.span K {p}).exists_isCompl
  have size := Submodule.finrank_add_eq_of_isCompl hP
  rw [finrank_span_singleton pn,show finrank K (P3 K) = 3 by simp [P3]] at size
  have dp : finrank K P = 2 := by omega
  have : Nontrivial P := Module.nontrivial_of_finrank_pos (by rw [dp];decide : 0 < finrank K P)
  let F : W →ₗ[K] P →ₗ[K] (V K ⧸ L) :=
    { toFun D := L.mkQ.comp (D.val.domRestrict P)
      map_add' := by intros;apply LinearMap.ext;intro u;simp
      map_smul' := by intros;apply LinearMap.ext;intro u;simp }
  have sz : finrank K P = finrank K (V K ⧸ L) := by
    rw [Submodule.finrank_quotient,dp,dl,show finrank K (V K) = 4 by simp [V]]
  by_contra no
  have one := finrank_right_le_one_of_nonsingular_bilinear (K:=K) (T:=↥P) (U:=↥W) (V:=(V K ⧸ L)) sz F.flip (by
    intro u D h
    by_cases z : D.val = 0
    · exact Or.inr (Subtype.ext z)
    left
    by_contra un
    apply no
    refine ⟨_,D.property,z,u.val,?_,(Submodule.Quotient.mk_eq_zero L).mp h⟩
    intro uh
    exact un (Subtype.ext (Submodule.disjoint_def.mp hP.disjoint _ uh u.property)))
  omega

end
end Length39.Small.Loss

namespace Length39.Small.Loss
open Matrix Module MMRank Projection44 Rank38 Square39 Moving39 Rank344 Five39 High39 SixLimit
noncomputable section
variable {K : Type*} [Field K]
variable {C : Submodule K (M4 K)} {J : Chart K} {R : Test K} {f : V K}
variable {D E : ColMap K} {H : Submodule K (Chart K)} {p u v : P3 K}

theorem select_pair [IsAlgClosed K]
    (hi : ∀ u : P3 K, u ≠ 0 → 3 ≤ finrank K ((Rank38.rowEval u).domRestrict H).range)
    (onto : Function.Surjective ((Rank38.rowEval p).domRestrict H))
    (big : 2 ≤ finrank K (sym H)) :
    ∃ D ∈ sym H, ∃ E ∈ sym H, D p ≠ 0 ∧ E p ∉ Submodule.span K {D p} ∧
      D.range ⊔ E.range = ⊤ ∧ (E p ∈ D.range ∨ E.range ≤ Submodule.span K {E p}) := by
  obtain ⟨P,hP,Q,hQ,Pn,Qn⟩ := Plane.choose_pair _ big
  let W := Submodule.span K {P,Q}
  have dw : finrank K W = 2 := span_pair Pn Qn
  have sub : W ≤ sym H := Submodule.span_le.mpr (by
    intro x hx
    rcases hx with rfl|hx
    · exact hP
    rw [Set.mem_singleton_iff.mp hx];exact hQ)
  let F := (LinearMap.applyₗ (R:=K) (M₂:=V K) p).domRestrict W
  have inj : Function.Injective F := by
    intro x y ex
    exact Subtype.ext (sub_eq_zero.mp (Plane.unique_eval
      ((sym H).sub_mem (sub x.property) (sub y.property))
      (show (x.val-y.val) p = 0 from sub_eq_zero.mpr ex) onto))
  have dim : finrank K F.range = 2 := (LinearMap.finrank_range_of_inj inj).trans dw
  have pn : p ≠ 0 := by
    intro z
    exact (point_independent onto hP hQ Pn Qn).1 (by rw [z,map_zero])
  obtain ⟨D,d,dn,u,out,hit⟩ := member W dw pn F.range dim
  obtain ⟨E,e,en⟩ := avoid (W:=W) dw.ge dn
  have top := Plane.pair_top hi ⟨p,onto⟩ (sub d) (sub e) dn en
  obtain ⟨dp,ep⟩ := point_independent onto (sub d) (sub e) dn en
  by_cases fi : Function.Injective D
  · refine ⟨D,sub d,E,sub e,dp,ep,top,Or.inl ?_⟩
    have outside : D u ∉ Submodule.span K {D p} := by
      intro h
      obtain ⟨c,hc⟩ := Submodule.mem_span_singleton.mp h
      exact out (Submodule.mem_span_singleton.mpr ⟨c,fi (by rw [map_smul,hc])⟩)
    have join : Submodule.span K {D p,D u} ≤ F.range := by
      apply Submodule.span_le.mpr
      intro x hx
      rcases hx with rfl|hx
      · exact ⟨⟨D,d⟩,rfl⟩
      rw [Set.mem_singleton_iff.mp hx];exact hit
    have eq := Submodule.eq_of_le_of_finrank_le join (dim.trans (span_pair dp outside).symm).le
    have inc : Submodule.span K {D p,D u} ≤ D.range := by
      apply Submodule.span_le.mpr
      intro x hx
      rcases hx with rfl|hx
      · exact ⟨p,rfl⟩
      exact ⟨u,(Set.mem_singleton_iff.mp hx).symm⟩
    exact inc (eq.ge ⟨⟨E,e⟩,rfl⟩)
  have epn : E p ≠ 0 := fun h => ep (h.symm ▸ Submodule.zero_mem _)
  have back : D p ∉ Submodule.span K {E p} := by
    intro h
    obtain ⟨c,hc⟩ := Submodule.mem_span_singleton.mp h
    have cn : c ≠ 0 := fun z => dp (hc.symm.trans (by rw [z,zero_smul]))
    exact ep (Submodule.mem_span_singleton.mpr ⟨c⁻¹,by rw [← hc,inv_smul_smul₀ cn]⟩)
  refine ⟨E,sub e,D,sub d,epn,back,(sup_comm _ _).trans top,Or.inr ?_⟩
  have b := Plane.singular_dim hi (sub d) fi
  have r := D.finrank_range_add_finrank_ker
  rw [show finrank K (P3 K) = 3 by simp [P3]] at r
  exact (Submodule.eq_of_le_of_finrank_le
    ((Submodule.span_singleton_le_iff_mem _ _).mpr (show D p ∈ D.range from ⟨p,rfl⟩))
    (by rw [finrank_span_singleton dp];omega)).ge

end
end Length39.Small.Loss

namespace Length39.Small.Loss
open Matrix Module MMRank Projection44 Rank38 Square39 Moving39 Rank344 Five39 High39 SixLimit
noncomputable section
variable {K : Type*} [Field K]
variable {C : Submodule K (M4 K)} {J : Chart K} {R : Test K} {f : V K}
variable {D E : ColMap K} {H : Submodule K (Chart K)} {p u v : P3 K}
open LiftSix

abbrev out (C : Submodule K (M4 K)) : V K →ₗ[K] C →ₗ[K] V K :=
  ((vecMulBilin K K).flip.comp C.subtype).flip

abbrev loc (C : Submodule K (M4 K)) (J : Chart K) : P3 K →ₗ[K] C →ₗ[K] V K :=
  (out C).comp J.vecMulLinear

theorem choose_aux (p u : P3 K) :
    ∃ q y : P3 K, p ⬝ᵥ q = 0 ∧ u ⬝ᵥ q = 0 ∧ y ⬝ᵥ q = 1 := by
  classical
  let L := Submodule.span K {p,u}
  have d : finrank K L ≤ 2 := by
    have hi := finrank_span_le_card (R:=K) ({p,u} : Set (P3 K))
    rw [Set.toFinset_card,Set.fintypeCard_eq_ncard] at hi
    have h := hi.trans (Set.ncard_insert_le p {u})
    rw [Set.ncard_singleton] at h
    exact h
  have nz : coordinateOrthogonal L ≠ ⊥ := by
    intro bot
    have z := finrank_coordinateOrthogonal L
    rw [bot,finrank_bot,Fintype.card_fin] at z
    exact (show ∀ n : ℕ, n ≤ 2 → 0 = 3 - n → False by omega) _ d z
  obtain ⟨q,hq,qn⟩ := (Submodule.ne_bot_iff _).mp nz
  obtain ⟨y,hy⟩ := exists_dotProduct_eq_one _ qn
  exact ⟨q,y,hq _ (Submodule.subset_span (by simp)),hq _ (Submodule.subset_span (by simp)),hy⟩

variable (W : LiftSix.Window C f J R)

include W in
theorem variation [Infinite K] (h : Fits C J (transposeColumn D)) (q : P3 K) :
    ∃ δ : End K (V K), ∀ X : C, ∀ r : V K, ∀ x y : P3 K,
      (f ⬝ᵥ r) * skew δ X.val (x ᵥ* J) (y ᵥ* J) =
        (x ⬝ᵥ q) * skew (extend R (transposeColumn D)) X.val (y ᵥ* J) r +
        (y ⬝ᵥ q) * skew (extend R (transposeColumn D)) X.val r (x ᵥ* J) := by
  let g := R *ᵥ q
  let d := extend R (transposeColumn D)
  have hi (t : K) : finrank K (wedge C g - t • wedge C f).range ≤ finrank K (wedge C f).range := by
    rw [← map_smul,← map_sub]
    exact W.gen _
  obtain ⟨δ,hδ⟩ := Small.tangent _ _ hi _ (h.kernel W.fn W.right W.jf)
  refine ⟨δ,?_⟩
  intro X r x y
  have a (w : P3 K) : f ⬝ᵥ (w ᵥ* J) = 0 := by
    rw [dotProduct_comm,← dotProduct_mulVec,W.jf,dotProduct_zero]
  have b (w : P3 K) : g ⬝ᵥ (w ᵥ* J) = w ⬝ᵥ q := by
    rw [dotProduct_comm,← dotProduct_mulVec]
    unfold g
    rw [mulVec_mulVec,W.right,one_mulVec]
  have zero : skew d X.val (x ᵥ* J) (y ᵥ* J) = 0 := by
    unfold LiftSix.skew d
    rw [dot_extend W.right,dot_extend W.right,vecMul_vecMul,vecMul_vecMul]
    exact sub_eq_zero.mpr (h _ X.property x y)
  have e := congrFun (congrFun (congrFun (congrFun hδ X) r) (x ᵥ* J)) (y ᵥ* J)
  unfold d at zero
  simpa only [LiftSix.wedge,LinearMap.coe_mk,AddHom.coe_mk,a,b,zero_mul,zero,add_zero,
    zero_add,mul_zero] using e

end
end Length39.Small.Loss

namespace Length39.Small.Loss
open Matrix Module MMRank Projection44 Rank38 Square39 Moving39 Rank344 Five39 High39 SixLimit
noncomputable section
variable {K : Type*} [Field K]
variable {C : Submodule K (M4 K)} {J : Chart K} {R : Test K} {f : V K}
variable {D E : ColMap K} {H : Submodule K (Chart K)} {p u v : P3 K}
open LiftSix

theorem extend_symmetry [Infinite K] (W : LiftSix.Window C f J R)
    (h : Fits C J (transposeColumn D))
    (T : P3 K →ₗ[K] End K C) (unit : T p = LinearMap.id)
    (symm : ∀ y z X, loc C J y (T z X) = loc C J z (T y X)) :
    ∀ r u X, out C r X ⬝ᵥ D u = out C r (T u X) ⬝ᵥ D p := by
  intro r u X
  obtain ⟨q,y,pq,uq,yq⟩ := choose_aux p u
  obtain ⟨δ,move⟩ := variation W h q
  have act (v : P3 K) (Y : C) : ((p ᵥ* J) ᵥ* (T v Y).val) = ((v ᵥ* J) ᵥ* Y.val) := by
    change loc C J p (T v Y) = loc C J v Y
    rw [symm,unit,LinearMap.id_apply]
  have cross : ((y ᵥ* J) ᵥ* (T u X).val) = ((u ᵥ* J) ᵥ* (T y X).val) := symm y u X
  obtain ⟨r₀,hr⟩ := exists_dotProduct_eq_one _ W.fn
  have hm := move (T y X) r₀ p u
  rw [dotProduct_comm f r₀,hr,one_mul,pq,uq,zero_mul,zero_mul,add_zero] at hm
  unfold LiftSix.skew at hm
  rw [act] at hm
  have eq : LiftSix.skew δ X.val (u ᵥ* J) (y ᵥ* J) =
      LiftSix.skew δ (T u X).val (p ᵥ* J) (y ᵥ* J) := by
    unfold LiftSix.skew
    rw [act,cross,sub_eq_zero.mp hm]
  have m := move X r u y
  have n := move (T u X) r p y
  rw [eq,n,uq,pq,yq,zero_mul,zero_mul,one_mul,one_mul,zero_add,zero_add] at m
  unfold LiftSix.skew at m
  rw [act,dot_extend W.right,dot_extend W.right,transpose_pair,transpose_pair] at m
  exact (sub_left_inj.mp m).symm

end
end Length39.Small.Loss

namespace Length39.Small.Loss
open Matrix Module MMRank Projection44 Rank38 Square39 Moving39 Rank344 Five39 High39 SixLimit
noncomputable section
variable {K : Type*} [Field K]
variable {C : Submodule K (M4 K)} {J : Chart K} {R : Test K} {f : V K}
variable {D E : ColMap K} {H : Submodule K (Chart K)} {p u v : P3 K}
open LiftSix

theorem transfer (im : C.map (mulLeftLinearMap (Fin 4) K J) = H)
    (d : D ∈ sym H) :
    (∀ u v x, loc C J u x ⬝ᵥ D v = loc C J v x ⬝ᵥ D u) ∧
    Fits C J (transposeColumn D) := by
  constructor
  · intro u v X
    change ((u ᵥ* J) ᵥ* X.val) ⬝ᵥ D v = ((v ᵥ* J) ᵥ* X.val) ⬝ᵥ D u
    rw [vecMul_vecMul,vecMul_vecMul]
    exact d _ (im.le ⟨_,X.property,rfl⟩) _ _
  intro X hx u v
  rw [transpose_pair,transpose_pair]
  exact d _ (im.le ⟨_,hx,rfl⟩) _ _

theorem find_kernel (im : C.map (mulLeftLinearMap (Fin 4) K J) = H)
    (dim : finrank K C = 5) (dh : finrank K H = 5)
    (on : Function.Surjective ((Rank38.rowEval p).domRestrict H))
    (large : ∀ X ∈ H, p ᵥ* X = 0 → X ≠ 0 → 2 ≤ finrank K X.vecMulLinear.range) :
    Function.Surjective (loc C J p) ∧ ∃ k : C, k ≠ 0 ∧
      (loc C J p).ker = Submodule.span K {k} ∧
      2 ≤ finrank K ((loc C J).flip k).range := by
  let M := (mulLeftLinearMap (Fin 4) K J).domRestrict C
  have range : M.range = H := (LinearMap.range_domRestrict _ _).trans im
  have inj : Function.Injective M := by
    have h := M.finrank_range_add_finrank_ker
    rw [range,dh,dim] at h
    exact LinearMap.ker_eq_bot.mp (Submodule.finrank_eq_zero.mp (by omega))
  have rel (u : P3 K) (X : C) : loc C J u X = u ᵥ* (M X) :=
    vecMul_vecMul u J X.val
  have onto : Function.Surjective (loc C J p) := by
    intro y
    obtain ⟨Y,h⟩ := on y
    obtain ⟨X,hX⟩ := range.ge Y.property
    exact ⟨X, by rw [rel,hX];exact h⟩
  have h := (loc C J p).finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr onto,finrank_top,dim,
    show finrank K (V K) = 4 by simp [V]] at h
  obtain ⟨k,hk,kn⟩ := (loc C J p).ker.ne_bot_iff.mp (Submodule.one_le_finrank_iff.mp (by omega))
  refine ⟨onto,k,kn,?_,?_⟩
  · exact (Submodule.eq_of_le_of_finrank_le
      ((Submodule.span_singleton_le_iff_mem _ _).mpr hk) (by rw [finrank_span_singleton kn];omega)).symm
  have eq : (loc C J).flip k = (M k).vecMulLinear := LinearMap.ext (fun u => rel u k)
  rw [eq]
  exact large (M k) (range.le ⟨_,rfl⟩) ((rel p k).symm.trans (LinearMap.mem_ker.mp hk))
    (fun e => kn (inj (e.trans (map_zero _).symm)))

end
end Length39.Small.Loss

namespace Length39.Small.Loss
open Matrix Module MMRank Projection44 Rank38 Square39 Moving39 Rank344 Five39 High39 SixLimit
noncomputable section
variable {K : Type*} [Field K]
variable {C : Submodule K (M4 K)} {J : Chart K} {R : Test K} {f : V K}
variable {D E : ColMap K} {H : Submodule K (Chart K)} {p u v : P3 K}
open LiftSix

variable {I : Type*} [Fintype I] {a : Square K I} {η : V K} {S : Set (V K)}
variable [IsAlgClosed K] [CharZero K]

theorem bad_row (G : Low a η J R f) (rect : RectBound K 3 33) (dim : finrank K C = 5)
    (im : C.map (mulLeftLinearMap (Fin 4) K J) = projected a η J)
    (gen : LiftSix.Generic C f) :
    ∃ v : V K, v ≠ 0 ∧ 3 ≤ finrank K ((Full.rowEval v).domRestrict C).ker := by
  obtain ⟨p,hp,good⟩ := G.strong rect
  have W : LiftSix.Window C f J R := ⟨G.fn,G.rd.core.hR,G.rd.hf,gen⟩
  obtain ⟨onto,k,nz,ker,rank⟩ := find_kernel (p:=p) im dim G.five hp good
  obtain ⟨D,d,E,e,dn,off,full,pair⟩ :=
    select_pair (H:=projected a η J) (p:=p) G.eval_three hp G.big_sym
  obtain ⟨d',ds⟩ := transfer im d
  obtain ⟨e',es⟩ := transfer im e
  obtain ⟨T,unit,symmetry⟩ := LowComm.operators (loc C J) D E d' e' p onto k ker rank dn off
  have plane : ∃ P : Submodule K (V K), finrank K P = 3 ∧
      ∀ v ∈ P, ∃ u, out C v = loc C J u := by
    refine ⟨J.vecMulLinear.range,?_,?_⟩
    · rw [LinearMap.finrank_range_of_inj (rows_inj _ _ G.rd.core.hR),
        finrank_fintype_fun_eq_card,Fintype.card_fin]
    rintro _ ⟨u,rfl⟩
    exact ⟨u,rfl⟩
  obtain ⟨v,vn,loss⟩ := LowComm.loss (loc C J) (out C) D E p T k dim nz ker rank unit
    symmetry full pair (fun u x => d' u p x) (fun u x => e' u p x)
    (extend_symmetry W ds T unit symmetry) (extend_symmetry W es T unit symmetry) plane
  have eq : out C v = (Full.rowEval v).domRestrict C := LinearMap.ext (fun _ => rfl)
  rw [eq] at loss
  exact ⟨v,vn,loss⟩

theorem no_fixed_five (A : Data a η S 2) (rect : RectBound K 3 33)
    (C : Submodule K (M4 K)) (dim : finrank K C = 5) (lift : LowLift.Dense a η S C) :
    False := by
  obtain ⟨U,op,ne,gen⟩ := LiftSix.some_generic C
  obtain ⟨f,⟨_,fu⟩,c,J,R,G,im,_⟩ := lift U op ne
  exact no_low_lift A rect C dim (bad_row G rect dim im (gen f fu)) lift

end
end Length39.Small.Loss
#print axioms Length39.Small.Loss.no_fixed_five
