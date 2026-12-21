module

public import PlanePoint40
public import LowEval40

@[expose] public section

/-! On a dense family of planes in each low chart the column space
has dimension at least three. -/
namespace Length39.Small.Plane
open Matrix Module MMRank Projection44 Rank38 Square39 Moving39 High39
open High39.Last
noncomputable section
variable {K I : Type*} [Field K] [Fintype I]
variable {a : Square K I} {η : V K} {S : Set (V K)} {f v : V K}
variable {J : Chart K} {R : Test K} {C : Submodule K (M4 K)}
variable {D E : ColMap K}

section
variable {X Y Z : Type*} [AddCommGroup X] [Module K X]
  [AddCommGroup Y] [Module K Y] [FiniteDimensional K Y] [AddCommGroup Z] [Module K Z]

theorem meet [Infinite K] (S T : Set X) (s : OpenLine K S) (t : OpenLine K T)
    (hs : S.Nonempty) (ht : T.Nonempty) : (S ∩ T).Nonempty := by
  obtain ⟨x,hx⟩ := hs
  obtain ⟨y,hy⟩ := ht
  have inj : Function.Injective (fun a : K => 1-a) := by intro a b e; change (1 : K)-a=1-b at e; exact sub_right_inj.mp e
  have exc := (s x hx (y-x)).union ((t y hy (x-y)).preimage inj.injOn)
  obtain ⟨c,hc⟩ := exc.exists_notMem
  refine ⟨x+c • (y-x),by_contra (fun h => hc (Or.inl h)),?_⟩
  have eq : x+c • (y-x) = y+(1-c) • (x-y) := by
    module
  rw [eq]
  exact by_contra (fun h => hc (Or.inr h))


theorem extend_two [Infinite K] (T : X →ₗ[K] Y →ₗ[K] Z)
    (U : Set X) (op : OpenLine K U) (ne : U.Nonempty)
    (low : ∀ x ∈ U, finrank K (T x).range ≤ 2) (y : X) :
    finrank K (T y).range ≤ 2 := by
  obtain ⟨x,mem,h⟩ := meet _ _ op (kernel_open T (finrank K (T y).ker))
    ne ⟨y,show finrank K (T y).ker ≤ finrank K (T y).ker from le_rfl⟩
  change finrank K (T x).ker ≤ finrank K (T y).ker at h
  have e := (T x).finrank_range_add_finrank_ker
  have d := (T y).finrank_range_add_finrank_ker
  have := low x mem
  omega

theorem cross_onto (x : P3 K) : ∃ u v : P3 K, crossProduct u v = x := by
  by_cases xn : x = 0
  · exact ⟨0,0,(cross_self _).trans xn.symm⟩
  have size := hyper_dim x xn
  obtain ⟨v,hv,vn⟩ := (coordinateHyperplane x).ne_bot_iff.mp
    (Submodule.one_le_finrank_iff.mp (by omega))
  obtain ⟨u,hu⟩ := exists_dotProduct_eq_one _ vn
  refine ⟨crossProduct u x,v,?_⟩
  rw [cross_cross_eq_smul_sub_smul,hu,show x ⬝ᵥ v = 0 from hv,one_smul,zero_smul,sub_zero]

theorem extend_cross [Infinite K] (T : P3 K →ₗ[K] Y →ₗ[K] Z)
    (U : Set (P3 K × P3 K)) (op : OpenLine K U) (ne : U.Nonempty)
    (low : ∀ p ∈ U, finrank K (T (crossProduct p.1 p.2)).range ≤ 2)
    (x : P3 K) : finrank K (T x).range ≤ 2 := by
  obtain ⟨u,v,rfl⟩ := cross_onto x
  obtain ⟨⟨r,s⟩,h⟩ := ne
  have left : OpenLine K {t | (t,s) ∈ U} := by
    intro b hb z
    simpa only [Prod.mk_add_mk,Prod.smul_mk,smul_zero,add_zero,Set.mem_ofPred_eq]
      using op (b,s) hb (z,0)
  refine extend_two (T.comp (crossProduct.flip v)) _ left ⟨r,h⟩ ?_ u
  intro t ht
  have right : OpenLine K {b | (t,b) ∈ U} := by
    intro b hb z
    simpa only [Prod.mk_add_mk,Prod.smul_mk,smul_zero,add_zero,Set.mem_ofPred_eq]
      using op (t,b) hb (0,z)
  exact extend_two (T.comp (crossProduct t)) _ right ⟨s,ht⟩ (fun b hb => low (t,b) hb) v

end

theorem units (fr : Frame a η J R) :
    let S := {p : P3 K × P3 K | ∀ i, word a η J p.1 i ≠ 0}
    OpenLine K S ∧ S.Nonempty := by
  obtain ⟨u,hu⟩ := fr.h1
  constructor
  · intro p hp q
    let L (i : I) := ((LinearMap.proj i).comp ((word a η J).comp
      (LinearMap.fst K (P3 K) (P3 K)))).ker
    have m (i : I) : p ∉ L i := hp i
    apply (Set.finite_iUnion (fun i => outside_open (L i) p (m i) q)).subset
    intro c hc
    change ¬ (∀ i, word a η J (p+c • q).1 i ≠ 0) at hc
    push Not at hc
    obtain ⟨i,hi⟩ := hc
    exact Set.mem_iUnion.mpr ⟨i,fun hh => hh hi⟩
  refine ⟨(u,0),fun i => ?_⟩
  change word a η J u i ≠ 0
  rw [show word a η J u = 1 from hu,Pi.one_apply]
  exact one_ne_zero

theorem fresh [CharZero K] [IsAlgClosed K] (G : Low a η J R f) (rect : RectBound K 3 33)
    (d : D ∈ SixLimit.columns a η J G.rd.hf) (e : E ∈ SixLimit.columns a η J G.rd.hf)
    (dn : D ≠ 0) (en : E ∉ Submodule.span K {D}) :
    {p | Function.Injective (pair (joined D) (joined E) p)}.Nonempty := by
  have ds := SixLimit.sym_ordinary G.rd G.fn d
  have es := SixLimit.sym_ordinary G.rd G.fn e
  obtain ⟨u,hu⟩ := G.onto rect
  refine ⟨(u,u),pair_inj ?_ ?_⟩
  · intro bad
    exact dn (unique_eval ds (congrArg Prod.fst bad) hu)
  intro bad
  obtain ⟨c,hc⟩ := Submodule.mem_span_singleton.mp bad
  apply en
  refine Submodule.mem_span_singleton.mpr ⟨c,sub_eq_zero.mp ?_⟩
  apply unique_eval ((SixLimit.sym (projected a η J)).sub_mem ((SixLimit.sym (projected a η J)).smul_mem c ds) es) _ hu
  rw [LinearMap.sub_apply,LinearMap.smul_apply,sub_eq_zero]
  exact congrArg Prod.fst hc

theorem contradict [CharZero K] [IsAlgClosed K] (G : Low a η J R f)
    (rect : RectBound K 3 33)
    (d : D ∈ SixLimit.columns a η J G.rd.hf) (e : E ∈ SixLimit.columns a η J G.rd.hf)
    (dn : D ≠ 0) (en : E ∉ Submodule.span K {D})
    (inj : Function.Injective D) (top : D.range ⊔ E.range = ⊤)
    (T : Set (P3 K × P3 K)) (ot : OpenLine K T) (nt : T.Nonempty)
    (low : ∀ p ∈ T, finrank K (onPlane a η J p) ≤ 2) : False := by
  have op := inj_open (pair (joined D) (joined E))
  have live := fresh G rect d e dn en
  obtain ⟨line,non⟩ := units G.rd.core
  have both := meet _ _ line op non live
  have all := meet _ _ ot (line.inter op) nt both
  refine impossible G rect inj top ⟨?_,op_rank G.rd.core,total G dn en⟩
  apply extend_cross _ _ (ot.inter (line.inter op)) all
  rintro ⟨u,v⟩ ⟨ht,unit,ind⟩
  exact point_cap G unit ind (pair_eq d e ind (low _ ht)).symm

end
end Length39.Small.Plane

namespace Length39.Small
open Matrix Module MMRank Projection44 Rank38 Square39 Moving39 High39
variable {K I : Type*} [Field K] [Fintype I] [CharZero K] [IsAlgClosed K]
variable {a : Square K I} {η f : V K} {J : Chart K} {R : Test K}

theorem Low.plane_large (G : Low a η J R f) (rect : RectBound K 3 33) :
    ∀ T : Set (P3 K × P3 K), OpenLine K T → T.Nonempty →
      ∃ uv ∈ T, 3 ≤ finrank K (planeColumns a η (uv.1 ᵥ* J) (uv.2 ᵥ* J)) := by
  intro T ot nt
  by_contra! bad
  have low (p) (hp : p ∈ T) : finrank K (Plane.onPlane a η J p) ≤ 2 :=
    Nat.le_of_lt_succ (bad p hp)
  let W := SixLimit.columns a η J G.rd.hf
  have h : 2 ≤ finrank K W :=
    G.maps.trans_eq (SixLimit.columns_dim G.fn G.rd.hf G.rd.core.hR).symm
  obtain ⟨D,d,E,e,dn,en⟩ := Plane.choose_pair W h
  have ds := SixLimit.sym_ordinary G.rd G.fn d
  have es := SixLimit.sym_ordinary G.rd G.fn e
  have full := G.onto rect
  have top := Plane.pair_top G.eval_three full ds es dn en
  rcases Plane.one_injective G.eval_three full ds es dn en with inj|inj
  · exact Plane.contradict G rect d e dn en inj top T ot nt low
  have nz : E ≠ 0 := fun eq => en (eq.symm ▸ (Submodule.zero_mem _))
  have out : D ∉ Submodule.span K {E} := by
    intro bad
    obtain ⟨c,hc⟩ := Submodule.mem_span_singleton.mp bad
    have cn : c ≠ 0 := fun z => dn (hc.symm.trans (by rw [z,zero_smul]))
    apply en
    apply (Submodule.smul_mem_iff _ cn).mp
    rw [hc]
    exact Submodule.mem_span_singleton_self _
  exact Plane.contradict G rect e d nz out inj ((sup_comm _ _).trans top) T ot nt low

end Length39.Small

#print axioms Length39.Small.Low.plane_large

