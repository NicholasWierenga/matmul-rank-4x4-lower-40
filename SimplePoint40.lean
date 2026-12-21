module

public import NoThreeRows40

@[expose] public section

/-! A symmetric family of forms killing a common three-space lies on
a single line. On four rows a simple evaluation also restricts all full
column values at its argument to just one line. -/
namespace Length39.Three
open Matrix Module MMRank Projection44 Rank38 Square39 Moving39 Rank344 Five39 High39
open High39.Last Length39.Small
noncomputable section
variable {K I : Type*} [Field K] [Fintype I]
variable {a : Square K I} {η f u v : V K} {S : Set (V K)} {n : ℕ}
variable {F G : Maps K} {J : Chart K} {R : Test K} {c : I → Kˣ}

variable {L : Submodule K (Maps K)} {P : Submodule K (V K)}
    {T U : Family K} {x y l : V K} {d : Rank344.D a η}


theorem line_factor {X : Type*} [AddCommGroup X] [Module K X]
    (W : Submodule K X) [FiniteDimensional K W] (low : finrank K W ≤ 1)
    {x : X} (xm : x ∈ W) (xn : x ≠ 0) : W = Submodule.span K {x} :=
  lines_equal low (finrank_span_singleton xn).le xm
    (Submodule.subset_span (Set.mem_singleton _)) xn

theorem Concise.compression (C : Concise L) (big : 3 ≤ finrank K P)
    (fm : F ∈ L) (fn : F ≠ 0) (fx : P ≤ F.ker)
    (gm : G ∈ L) (gx : P ≤ G.ker) : G ∈ Submodule.span K {F} := by
  let D := coordinateOrthogonal P
  have sub (Q : Maps K) (qm : Q ∈ L) (zero : P ≤ Q.ker) : Q.range ≤ D := by
    rintro _ ⟨v,rfl⟩ p hp
    change p ⬝ᵥ Q v = 0
    rw [C.sym _ qm,LinearMap.mem_ker.mp (zero hp),dotProduct_zero]
  have dim : finrank K D ≤ 1 := by
    rw [show D = coordinateOrthogonal P from rfl,finrank_coordinateOrthogonal,Fintype.card_fin]
    exact (show ∀ n : ℕ, 3 ≤ n → 4-n ≤ 1 by omega) _ big
  obtain ⟨p,pm,pn⟩ := F.range.ne_bot_iff.mp (mt LinearMap.range_eq_bot.mp fn)
  have eq := line_factor D dim (sub _ fm fx pm) pn
  have line (Q : Maps K) (qm : Q ∈ L) (zero : P ≤ Q.ker) :
      Q ∈ Submodule.span K {sqForm p} := by
    obtain ⟨v,hv⟩ := exists_dotProduct_eq_one _ pn
    obtain ⟨t,ht⟩ := sq_unique (C.sym _ qm) v
      (show v ∈ (⊤ : Submodule K (V K)) from trivial)
      ((dotProduct_comm _ _).trans_ne (hv.trans_ne one_ne_zero))
      (by intro u _;exact eq.le (sub Q qm zero ⟨u,rfl⟩))
    exact Submodule.mem_span_singleton.mpr ⟨t,LinearMap.ext fun u => (ht u trivial).symm⟩
  exact (line_factor _ (finrank_span_singleton (sq_nonzero pn)).le
    (line _ fm fx) fn).le (line _ gm gx)

structure FourRows (a : Square K I) (η : V K) (S : Set (V K)) (d : Rank344.D a η) : Prop
    extends Boundary a η S where
  dn : d ≠ 0
  fourRows : finrank K (rowSpace a η) = 4
  rect : RectBound K 3 33

namespace FourRows
variable (A : FourRows a η S d)
include A

theorem inj : Function.Injective (forms a η d) := by
  rw [← LinearMap.ker_eq_bot,A.forms_ker A.dn,← Submodule.finrank_eq_zero]
  rw [annih,finrank_coordinateOrthogonal,Fintype.card_fin,A.fourRows]

theorem full (mF : F ∈ fullMaps a η) :
    Cubical (forms a η d).range ⊤ ((forms a η d).comp F) :=
  A.column_full A.dn mF ⊤

theorem dim_forms : finrank K (forms a η d).range = 4 :=
  (A.forms_dim A.dn).trans A.fourRows

theorem back_line {x y : V K} (h : forms a η d x ∈ Submodule.span K {forms a η d y}) :
    x ∈ Submodule.span K {y} := by
  obtain ⟨c,hc⟩ := Submodule.mem_span_singleton.mp h
  exact Submodule.mem_span_singleton.mpr ⟨c,A.inj (by rw [map_smul,hc])⟩

theorem rank (F : Maps K) :
    finrank K ((forms a η d).comp F).range = finrank K F.range := by
  rw [LinearMap.range_comp,← LinearMap.range_domRestrict]
  exact LinearMap.finrank_range_of_inj (fun _ _ h => Subtype.ext (A.inj h))

theorem at_kernel (mF : F ∈ fullMaps a η) (hx : x ∈ F.ker) :
    finrank K F.range + finrank K (atPoint (forms a η d).range x) ≤ 4 := by
  have z : x ∈ ((forms a η d).comp F).ker := LinearMap.mem_ker.mpr
    (by rw [LinearMap.comp_apply,LinearMap.mem_ker.mp hx,map_zero])
  have h := (A.full mF).cost (x:=x) ⟨trivial,z⟩
  rwa [← LinearMap.range_eq_map,A.rank,A.dim_forms] at h

theorem vanish (mF : F ∈ fullMaps a η) (hx : x ∈ F.ker) (y : V K) :
    forms a η d (F y) x = 0 := by
  have h := (A.full mF).swap y trivial x trivial
  rwa [LinearMap.comp_apply,LinearMap.comp_apply,LinearMap.mem_ker.mp hx,map_zero,
    LinearMap.zero_apply] at h

variable [IsAlgClosed K]

theorem system : Concise (forms a η d).range := A.concise A.rect A.dn

theorem short_point (xn : x ≠ 0) (low : finrank K (atPoint (forms a η d).range x) ≤ 1) :
    finrank K (fullZ a η) = 3 ∧
    ∀ F ∈ fullMaps a η, F x ≠ 0 → ∀ G ∈ fullMaps a η, G x ∈ Submodule.span K {F x} := by
  obtain ⟨Q,hQ,nz⟩ := A.system.live x xn
  have point : Q x ∈ atPoint (forms a η d).range x := ⟨_,hQ,rfl⟩
  have sub := (line_factor _ low point nz).le
  constructor
  · have j := A.toBoundary.dim
    by_contra ne
    rw [atPoint_eq] at sub
    have three := (A.special_square (by omega) A.dn xn nz (by rw [A.fourRows];decide)
      sub).1
    have := A.fourRows
    omega
  intro F mF nf G mG
  have small : finrank K (Submodule.span K {sqForm (Q x)}) ≤ 1 :=
    (finrank_span_singleton (sq_nonzero nz)).le
  have inSq (T : Maps K) (mT : T ∈ fullMaps a η) :
      forms a η d (T x) ∈ Submodule.span K {sqForm (Q x)} :=
    (A.full mT).square A.system nz (mem_pin.mpr sub)
  have ne : forms a η d (F x) ≠ 0 := fun e => nf (A.inj (e.trans (map_zero _).symm))
  exact A.back_line ((line_factor _ small (inSq _ mF) ne).le (inSq _ mG))

end FourRows
end
end Length39.Three

/-! Four distinct kernels on a rank-three pencil give two different
quadrics vanishing on the same three-space. -/
namespace Length39.Three
open Matrix Module MMRank Projection44 Rank38 Square39 Moving39 Rank344 Five39 High39
open High39.Last Length39.Small
noncomputable section
variable {K I : Type*} [Field K] [Fintype I]
variable {a : Square K I} {η f u v : V K} {S : Set (V K)} {n : ℕ}
variable {F G : Maps K} {J : Chart K} {R : Test K} {c : I → Kˣ}

variable {L : Submodule K (Maps K)} {P : Submodule K (V K)}
    {T U : Family K} {x y l : V K} {d : Rank344.D a η}

variable {M N : Maps K} {r s t : K}


structure RootAt (a : Square K I) (η : V K) (F G : Maps K) (t : K) (x : V K) : Prop where
  nz : F x ≠ 0
  eq : G x = t • F x
  j : finrank K (fullZ a η) = 3
  fixed : ∀ M ∈ fullMaps a η, M x ∈ Submodule.span K {F x}

namespace RootAt

theorem nonzero (b : RootAt a η F G t x) : x ≠ 0 := fun e => b.nz (by rw [e,map_zero])

theorem separate (b : RootAt a η F G t x) (c : RootAt a η F G s y) (ne : s ≠ t) :
    y ∉ Submodule.span K {x} := by
  intro h
  obtain ⟨p,hp⟩ := Submodule.mem_span_singleton.mp h
  have e : G y = t • F y := by rw [← hp,map_smul,map_smul,b.eq,smul_comm]
  exact smul_ne_zero (sub_ne_zero.mpr ne) c.nz
    ((sub_smul _ _ _).trans (sub_eq_zero.mpr (c.eq.symm.trans e)))

theorem independent [IsAlgClosed K] (prep : Prepared a η)
    (b : RootAt a η F G t x) (c : RootAt a η F G s y) (ne : s ≠ t) :
    F y ∉ Submodule.span K {F x} := by
  intro h
  let W := Submodule.span K {F x}
  let Z := Submodule.span K {x} ⊔ Submodule.span K {y}
  have kill : ∀ M ∈ fullMaps a η, ∀ z ∈ Z, M z ∈ W := by
    intro M mM
    have sub : Z ≤ W.comap M :=
      sup_le (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr (b.fixed _ mM)))
        (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr
          ((Submodule.span_le.mpr (Set.singleton_subset_iff.mpr h)) (c.fixed _ mM))))
    exact fun _ hz => sub hz
  have cap := full_line_limit prep b.j (finrank_span_singleton b.nz) kill
  rw [show Z = Submodule.span K {x} ⊔ Submodule.span K {y} from rfl,
    Submodule.finrank_sup_span_singleton (b.separate c ne),finrank_span_singleton b.nonzero] at cap
  contradiction

theorem cross (A : FourRows a η S d) (mF : F ∈ fullMaps a η) (mG : G ∈ fullMaps a η)
    (b : RootAt a η F G t x) (c : RootAt a η F G s y) (ne : s ≠ t) :
    forms a η d (F y) x = 0 := by
  have e := (A.full mG).swap y trivial x trivial
  rw [LinearMap.comp_apply,LinearMap.comp_apply,b.eq,c.eq,map_smul,map_smul,
    LinearMap.smul_apply,LinearMap.smul_apply] at e
  have f : forms a η d (F x) y = forms a η d (F y) x := (A.full mF).swap _ trivial _ trivial
  rw [f] at e
  exact (smul_eq_zero.mp ((sub_smul _ _ _).trans (sub_eq_zero.mpr e))).resolve_left
    (sub_ne_zero.mpr ne)

end RootAt

namespace FourRows
variable [IsAlgClosed K] (A : FourRows a η S d)
include A

theorem root (mF : F ∈ fullMaps a η) (three : finrank K F.range = 3)
    (xn : x ≠ 0) (hx : x ∈ F.ker) (mG : G ∈ fullMaps a η) (gx : G x ≠ 0)
    (all : ∀ H ∈ fullMaps a η, ¬ Function.Injective H) (D : Set K) (finite : D.Finite) :
    ∃ t ∉ D, ∃ y : V K, RootAt a η F G t y := by
  obtain ⟨t,ht⟩ := (finite.union (Rank38.finite_drop F G)).exists_notMem
  let H := G - t • F
  have hi : 3 ≤ finrank K H.range := three.ge.trans (le_of_not_gt (fun h => ht (Or.inr h)))
  have mH : H ∈ fullMaps a η := (fullMaps a η).sub_mem mG ((fullMaps a η).smul_mem t mF)
  obtain ⟨y,hy,yn⟩ := H.ker.ne_bot_iff.mp (mt LinearMap.ker_eq_bot.mp (all _ mH))
  have eq : G y = t • F y := sub_eq_zero.mp (LinearMap.mem_ker.mp hy)
  have fy : F y ≠ 0 := by
    intro e
    have dim := F.finrank_range_add_finrank_ker
    rw [show finrank K (V K) = 4 by simp [V]] at dim
    have line := line_factor F.ker (by omega) hx xn
    obtain ⟨u,rfl⟩ := Submodule.mem_span_singleton.mp (line.le (LinearMap.mem_ker.mpr e))
    have nz : u ≠ 0 := fun h => yn (by rw [h,zero_smul])
    exact smul_ne_zero nz gx (by rw [← map_smul,eq,e,smul_zero])
  have cost := A.at_kernel mH hy
  have info := A.short_point yn (by omega)
  exact ⟨t,fun h => ht (Or.inl h),y,fy,eq,info.1,info.2 F mF fy⟩

theorem no_three (all : ∀ H ∈ fullMaps a η, ¬ Function.Injective H)
    (mF : F ∈ fullMaps a η) (three : finrank K F.range = 3) : False := by
  obtain ⟨w,hw,wn⟩ := F.ker.ne_bot_iff.mp (mt LinearMap.ker_eq_bot.mp (all _ mF))
  obtain ⟨G,mG,gw⟩ := active_full A.data.win.prep A.pos wn
  have take := A.root mF three wn hw mG gw all
  obtain ⟨r,_,x,b⟩ := take ∅ Set.finite_empty
  obtain ⟨s,hs,y,c⟩ := take {r} (Set.finite_singleton _)
  obtain ⟨t,ht,z,e⟩ := take {r,s} ((Set.finite_singleton _).insert _)
  obtain ⟨u,hu,v,h⟩ := take {r,s,t} (((Set.finite_singleton _).insert _).insert _)
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff,not_or] at hs ht hu
  let P := Submodule.span K {w} ⊔ Submodule.span K {x}
  let D := P ⊔ Submodule.span K {y}
  have out : x ∉ Submodule.span K {w} := by
    intro m
    exact b.nz (LinearMap.mem_ker.mp
      ((Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hw)) m))
  have yo : y ∉ P := by
    intro m
    apply b.independent A.data.win.prep c hs
    have sub : P ≤ (Submodule.span K {F x}).comap F :=
      sup_le (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr (show F w ∈ Submodule.span K {F x}
        by rw [LinearMap.mem_ker.mp hw];exact Submodule.zero_mem _)))
        (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr
          (show F x ∈ Submodule.span K {F x} from Submodule.subset_span (Set.mem_singleton _))))
    exact sub m
  have dd : 3 ≤ finrank K D := by
    unfold D
    rw [Submodule.finrank_sup_span_singleton yo]
    unfold P
    rw [Submodule.finrank_sup_span_singleton out,finrank_span_singleton wn]
  have kill {i : K} {p : V K} (k : RootAt a η F G i p) (ir : i ≠ r) (is : i ≠ s) :
      D ≤ (forms a η d (F p)).ker := by
    exact sup_le (sup_le
      (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr
        (LinearMap.mem_ker.mpr (A.vanish mF hw p))))
      (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr
        (LinearMap.mem_ker.mpr (RootAt.cross A mF mG b k ir)))))
      (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr
        (LinearMap.mem_ker.mpr (RootAt.cross A mF mG c k is))))
  have nz : forms a η d (F z) ≠ 0 := fun eq => e.nz (A.inj (eq.trans (map_zero _).symm))
  exact (e.independent A.data.win.prep h hu.2.2)
    (A.back_line (A.system.compression dd ⟨_,rfl⟩ nz (kill e ht.1 ht.2) ⟨_,rfl⟩
      (kill h hu.1 hu.2.1)))

end FourRows
end
end Length39.Three
#print axioms Length39.Three.FourRows.no_three

/-! A rank-two pencil cannot be maximal either. Restrictions to one
kernel would have to take their values in one line. -/
namespace Length39.Three
open Matrix Module MMRank Projection44 Rank38 Square39 Moving39 Rank344 Five39 High39
open High39.Last Length39.Small
noncomputable section
variable {K I : Type*} [Field K] [Fintype I]
variable {a : Square K I} {η f u v : V K} {S : Set (V K)} {n : ℕ}
variable {F G : Maps K} {J : Chart K} {R : Test K} {c : I → Kˣ}

variable {L : Submodule K (Maps K)} {P : Submodule K (V K)}
    {T U : Family K} {x y l : V K} {d : Rank344.D a η}

variable {M N : Maps K} {r s t : K}


namespace FourRows
variable [IsAlgClosed K] (A : FourRows a η S d)
include A

theorem pair_bad (mF : F ∈ fullMaps a η) (mG : G ∈ fullMaps a η)
    (dF : finrank K F.range = 2) (many : 3 ≤ finrank K (F.ker ⊔ G.ker : Submodule K _))
    (le : F.range ≤ G.range) : False := by
  let P := F.ker ⊔ G.ker
  have kill (v : V K) (hv : v ∈ F.range) : P ≤ (forms a η d v).ker := by
    obtain ⟨w,hw⟩ := le hv
    obtain ⟨z,rfl⟩ := hv
    apply sup_le
    · exact fun x hx => A.vanish mF hx z
    rw [← hw]
    exact fun x hx => A.vanish mG hx w
  obtain ⟨v,hv,vn⟩ := F.range.ne_bot_iff.mp (Submodule.one_le_finrank_iff.mp (by omega))
  have nz : forms a η d v ≠ 0 := fun e => vn (A.inj (e.trans (map_zero _).symm))
  have sub : F.range ≤ Submodule.span K {v} := by
    intro w hw
    apply A.back_line
    exact A.system.compression many ⟨_,rfl⟩ nz (kill _ hv) ⟨_,rfl⟩ (kill _ hw)
  have cap := Submodule.finrank_mono sub
  rw [finrank_span_singleton vn,dF] at cap
  contradiction

theorem restrict_two (low : ∀ H ∈ fullMaps a η, finrank K H.range ≤ 2)
    (mF : F ∈ fullMaps a η) (dF : finrank K F.range = 2)
    (mG : G ∈ fullMaps a η) : finrank K (F.ker.map G) ≤ 1 := by
  by_contra! big
  have dim : finrank K (V K) = 4 := by simp [V]
  have df := F.finrank_range_add_finrank_ker
  have dg := G.finrank_range_add_finrank_ker
  have cnt := count_kernel G F.ker
  have sup := Submodule.finrank_sup_add_finrank_inf_eq F.ker G.ker
  have le : F.ker.map G ≤ G.range := by rintro _ ⟨x,_,rfl⟩;exact ⟨x,rfl⟩
  have hi := Submodule.finrank_mono le
  have cap := low _ mG
  have cover : F.ker ⊔ G.ker = ⊤ := Submodule.eq_top_of_finrank_eq (by omega)
  have bound := low _ ((fullMaps a η).add_mem mF mG)
  have inc : F.range ≤ G.range := by
    have sub := joint_range cover
    have eq : G.range = (F+G).range := Submodule.eq_of_le_of_finrank_le
      (le_sup_right.trans sub) (by omega)
    exact (le_sup_left.trans sub).trans eq.ge
  exact A.pair_bad mF mG dF (by rw [cover,finrank_top,dim];decide) inc

theorem two_short (low : ∀ H ∈ fullMaps a η, finrank K H.range ≤ 2)
    (mF : F ∈ fullMaps a η) (dF : finrank K F.range = 2)
    (mG : G ∈ fullMaps a η) (dG : finrank K G.range = 2)
    (hx : x ∈ F.ker) (nz : G x ≠ 0) :
    finrank K (fullZ a η) = 3 ∧ ∃ y : V K, y ∈ F.ker ∧ y ≠ 0 ∧ G y = 0 := by
  have dim : finrank K (V K) = 4 := by simp [V]
  have df := F.finrank_range_add_finrank_ker
  have dg := G.finrank_range_add_finrank_ker
  have strict : G.ker < F.ker ⊔ G.ker :=
    lt_of_le_not_ge le_sup_right (fun e => nz (e ((show F.ker ≤ F.ker ⊔ G.ker from le_sup_left) hx)))
  have hi := Submodule.finrank_lt_finrank_of_lt strict
  have out : ¬ F.range ≤ G.range := A.pair_bad mF mG dF (by omega)
  have high := Submodule.finrank_lt_finrank_of_lt
    (show G.range < F.range ⊔ G.range from lt_of_le_not_ge le_sup_right
      (fun e => out (le_sup_left.trans e)))
  have cap := A.restrict_two low mF dF mG
  have count := count_kernel G F.ker
  obtain ⟨y,hy,yn⟩ := (F.ker ⊓ G.ker : Submodule K _).ne_bot_iff.mp
    (Submodule.one_le_finrank_iff.mp (by omega))
  refine ⟨?_,y,hy.1,yn,hy.2⟩
  let L := (forms a η d).range
  let W := F.range ⊔ G.range
  have kill : W.map (forms a η d) ≤ cutMaps L y := by
    rintro _ ⟨z,hz,rfl⟩
    refine ⟨⟨z,rfl⟩,?_⟩
    obtain ⟨_,⟨u,rfl⟩,_,⟨v,rfl⟩,rfl⟩ := Submodule.mem_sup.mp hz
    change forms a η d (F u + G v) y = 0
    rw [map_add,LinearMap.add_apply,A.vanish mF hy.1,A.vanish mG hy.2,add_zero]
  have lim := Submodule.finrank_mono kill
  rw [← LinearMap.range_domRestrict,LinearMap.finrank_range_of_inj
    (fun _ _ h => Subtype.ext (A.inj h))] at lim
  have rank : 3 ≤ finrank K W := by rw [dG] at high;exact high
  have cnt : finrank K (atPoint L y) + finrank K (cutMaps L y) = 4 :=
    (count_kernel (LinearMap.applyₗ y) L).trans A.dim_forms
  exact (A.short_point yn
    ((show ∀ p q : ℕ, 3 ≤ q → p+q=4 → p ≤ 1 by omega) _ _ (rank.trans lim) cnt)).1

theorem two_unite (low : ∀ H ∈ fullMaps a η, finrank K H.range ≤ 2)
    (mF : F ∈ fullMaps a η) (dF : finrank K F.range = 2)
    (mG : G ∈ fullMaps a η) (hx : x ∈ F.ker) (nz : G x ≠ 0)
    (hy : y ∈ F.ker) (yn : y ≠ 0) (gy : G y = 0) :
    ∀ M ∈ fullMaps a η, ∀ z ∈ F.ker, M z ∈ Submodule.span K {G x} := by
  let W := Submodule.span K {G x}
  have act (M : Maps K) (mM : M ∈ fullMaps a η) (my : M y ≠ 0) :
      F.ker.map M = W := by
    have sub (T : Maps K) (mT : T ∈ fullMaps a η) (h : T y = M y) :
        F.ker.map T = Submodule.span K {M y} :=
      line_factor _ (A.restrict_two low mF dF mT) ⟨y,hy,h⟩ my
    have e : F.ker.map (G+M) = F.ker.map M := by
      rw [sub _ ((fullMaps a η).add_mem mG mM)
        (by rw [LinearMap.add_apply,gy,zero_add]),sub M mM rfl]
    have a : G x + M x ∈ F.ker.map M := e.le ⟨x,hx,rfl⟩
    have b := (F.ker.map M).sub_mem a (show M x ∈ F.ker.map M from ⟨_,hx,rfl⟩)
    rw [add_sub_cancel_right] at b
    exact line_factor _ (A.restrict_two low mF dF mM) b nz
  intro M mM z hz
  by_cases e : M y = 0
  · obtain ⟨T,mT,ty⟩ := active_full A.data.win.prep A.pos yn
    have one : M z + T z ∈ W := (act (M+T) ((fullMaps a η).add_mem mM mT)
      (by rw [LinearMap.add_apply,e,zero_add];exact ty)).le ⟨z,hz,rfl⟩
    have two : T z ∈ W := (act _ mT ty).le ⟨z,hz,rfl⟩
    exact (W.add_mem_iff_left two).mp one
  exact (act _ mM e).le ⟨z,hz,rfl⟩

theorem invertible : ∃ F ∈ fullMaps a η, Function.Injective F := by
  by_contra! bad
  have dim : finrank K (V K) = 4 := by simp [V]
  have low (H : Maps K) (mH : H ∈ fullMaps a η) : finrank K H.range ≤ 2 := by
    have e := H.finrank_range_add_finrank_ker
    have pos := Submodule.one_le_finrank_iff.mpr (mt LinearMap.ker_eq_bot.mp (bad H mH))
    exact (show ∀ n m : ℕ, n+m=4 → 1≤m → n ≠ 3 → n ≤ 2 by omega)
      _ _ (e.trans dim) pos (A.no_three bad mH)
  obtain ⟨F,mF,df⟩ := some_two A.data.win.prep A.pos
  have dF : finrank K F.range = 2 := le_antisymm (low _ mF) df
  have d := F.finrank_range_add_finrank_ker
  obtain ⟨x,hx,xn⟩ := F.ker.ne_bot_iff.mp (Submodule.one_le_finrank_iff.mp (by omega))
  obtain ⟨T,mT,tn⟩ := active_full A.data.win.prep A.pos xn
  obtain ⟨t,ht⟩ := (Rank38.finite_drop F T).exists_notMem
  let G := T - t • F
  have mG : G ∈ fullMaps a η := (fullMaps a η).sub_mem mT ((fullMaps a η).smul_mem t mF)
  have dG : finrank K G.range = 2 := le_antisymm (low _ mG) (df.trans (le_of_not_gt ht))
  have gx : G x ≠ 0 := by
    unfold G
    rw [LinearMap.sub_apply,LinearMap.smul_apply,LinearMap.mem_ker.mp hx,smul_zero,sub_zero]
    exact tn
  obtain ⟨j,y,hy,yn,gy⟩ := A.two_short low mF dF mG dG hx gx
  have one := full_line_limit A.data.win.prep j (finrank_span_singleton gx)
    (A.two_unite low mF dF mG hx gx hy yn gy)
  omega

end FourRows
end
end Length39.Three
#print axioms Length39.Three.FourRows.invertible

/-! A singular element of the column pencil forces a simple
evaluation. In particular all three second words are full. -/
namespace Length39.Three
open Matrix Module MMRank Projection44 Rank38 Square39 Moving39 Rank344 Five39 High39
open High39.Last Length39.Small
noncomputable section
variable {K I : Type*} [Field K] [Fintype I]
variable {a : Square K I} {η f u v : V K} {S : Set (V K)} {n : ℕ}
variable {F G : Maps K} {J : Chart K} {R : Test K} {c : I → Kˣ}

variable {L : Submodule K (Maps K)} {P : Submodule K (V K)}
    {T U : Family K} {x y l : V K} {d : Rank344.D a η}

variable {M N : Maps K} {r s t : K}


namespace FourRows
variable [IsAlgClosed K] (A : FourRows a η S d)
include A

omit [IsAlgClosed K] in
theorem Hess_image (mF : F ∈ fullMaps a η) (onto : Function.Surjective F) (x : V K) :
    atPoint (forms a η d).range x = (forms a η d (F x)).range := by
  ext v
  constructor
  · rintro ⟨_,⟨z,rfl⟩,rfl⟩
    obtain ⟨y,rfl⟩ := onto z
    have eq : forms a η d (F x) y = forms a η d (F y) x :=
      (A.full mF).swap x trivial y trivial
    exact ⟨y,eq⟩
  rintro ⟨y,rfl⟩
  have eq : forms a η d (F y) x = forms a η d (F x) y :=
    (A.full mF).swap y trivial x trivial
  exact ⟨forms a η d (F y),⟨F y,rfl⟩,eq⟩

theorem must_drop (mG : G ∈ fullMaps a η) (nz : G ≠ 0) (bad : ¬ Function.Injective G)
    (high : ∀ x, x ≠ 0 → 2 ≤ finrank K (atPoint (forms a η d).range x))
    (wide : ∀ y, y ≠ 0 → 2 ≤ finrank K (forms a η d y).range) : False := by
  have dim : finrank K (V K) = 4 := by simp [V]
  obtain ⟨x,hx,xn⟩ := G.ker.ne_bot_iff.mp (mt LinearMap.ker_eq_bot.mp bad)
  have low := A.at_kernel mG hx
  have hi := high _ xn
  have dg := G.finrank_range_add_finrank_ker
  let W := coordinateOrthogonal G.ker
  have sub (y : V K) (hy : y ∈ G.range) : (forms a η d y).range ≤ W := by
    obtain ⟨x,rfl⟩ := hy
    rintro _ ⟨u,rfl⟩ v hv
    change v ⬝ᵥ forms a η d (G x) u = 0
    rw [forms_sym A.data.win.prep.hη,A.vanish mG hv,dotProduct_zero]
  have dw : finrank K W = finrank K G.range := by
    unfold W
    rw [finrank_coordinateOrthogonal,Fintype.card_fin]
    exact (show ∀ p q : ℕ, p+q=4 → 4-q=p by omega) _ _ (dg.trans dim)
  obtain ⟨y,hy,yn⟩ := G.range.ne_bot_iff.mp (mt LinearMap.range_eq_bot.mp nz)
  have pos := (wide _ yn).trans ((Submodule.finrank_mono (sub _ hy)).trans dw.le)
  have two : finrank K G.range = 2 := by omega
  obtain ⟨P,hp⟩ := G.ker.exists_isCompl
  let T : G.range →ₗ[K] P →ₗ[K] W :=
    { toFun := fun y => ((forms a η d y.val).domRestrict P).codRestrict W
        (fun u => sub _ y.property ⟨u.val,rfl⟩)
      map_add' := by
        intro v w
        apply LinearMap.ext
        intro z
        apply Subtype.ext
        change forms a η d (v.val+w.val) z.val = forms a η d v.val z.val + forms a η d w.val z.val
        rw [map_add,LinearMap.add_apply]
      map_smul' := by
        intro c y
        apply LinearMap.ext
        intro z
        apply Subtype.ext
        change forms a η d (c • y.val) z.val = c • forms a η d y.val z.val
        rw [map_smul,LinearMap.smul_apply] }
  let _ : Nontrivial G.range := Module.nontrivial_of_finrank_pos (show 0 < finrank K G.range by omega)
  have ns (z : G.range) (u : P) (h : T z u = 0) : z = 0 ∨ u = 0 := by
    by_cases zn : z = 0
    · exact Or.inl zn
    have n : z.val ≠ 0 := fun e => zn (Subtype.ext e)
    have dt := (forms a η d z.val).finrank_range_add_finrank_ker
    have w := wide _ n
    have subker : G.ker ≤ (forms a η d z.val).ker := by
      obtain ⟨v,hv⟩ := z.property
      intro u hu
      rw [← hv]
      exact A.vanish mG hu v
    have eq := Submodule.eq_of_le_of_finrank_le subker (by omega)
    have mem : u.val ∈ (forms a η d z.val).ker := congrArg Subtype.val h
    exact Or.inr (Subtype.ext (Submodule.disjoint_def.mp hp.disjoint u.val (eq.ge mem) u.property))
  have small := finrank_right_le_one_of_nonsingular_bilinear dw.symm T ns
  have h := Submodule.finrank_add_eq_of_isCompl hp
  omega

theorem simple_point : ∃ x : V K, x ≠ 0 ∧ finrank K (atPoint (forms a η d).range x) ≤ 1 := by
  by_contra! no
  have high : ∀ x, x ≠ 0 → 2 ≤ finrank K (atPoint (forms a η d).range x) := no
  obtain ⟨F,mF,inj⟩ := A.invertible
  have onto := LinearMap.injective_iff_surjective.mp inj
  have big : 2 ≤ finrank K (fullMaps a η) := by
    have := A.count
    omega
  obtain ⟨G,mG,nz,bad⟩ := some_failure big
  apply A.must_drop mG nz bad high
  intro y yn
  obtain ⟨x,rfl⟩ := onto y
  rw [← A.Hess_image mF onto x]
  exact high _ (fun e => yn (by rw [e,map_zero]))

theorem all_three : finrank K (fullZ a η) = 3 := by
  obtain ⟨x,xn,lo⟩ := A.simple_point
  exact (A.short_point xn lo).1

theorem many : 3 ≤ finrank K (fullMaps a η) := by
  have := A.count
  rw [A.all_three] at this
  omega

end FourRows
end
end Length39.Three
#print axioms Length39.Three.FourRows.simple_point
