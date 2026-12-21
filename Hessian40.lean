module

public import SimplePoint40

@[expose] public section

/-! A pencil through an invertible full column can be chosen so that
no member loses three dimensions. -/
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

theorem parallel (mF : F ∈ fullMaps a η) (mG : G ∈ fullMaps a η)
    (df : finrank K F.range = 1) (dg : finrank K G.range = 1)
    (low : finrank K (F+G).range ≤ 1) : G ∈ Submodule.span K {F} := by
  have dim : finrank K (V K) = 4 := by simp [V]
  have dF := F.finrank_range_add_finrank_ker
  obtain ⟨_,⟨x,rfl⟩,nx⟩ := F.range.ne_bot_iff.mp (Submodule.one_le_finrank_iff.mp df.ge)
  have line := line_factor F.range df.le (show F x ∈ F.range from ⟨_,rfl⟩) nx
  have sub : G.range ≤ F.range := by
    by_cases eq : F.range = G.range
    · exact eq.ge
    have ker := pair_kernel df dg low eq
    rintro _ ⟨y,rfl⟩
    have nf : forms a η d (F x) ≠ 0 := fun h => nx (A.inj (h.trans (map_zero _).symm))
    apply line.ge
    apply A.back_line
    refine A.system.compression (P:=F.ker) (by omega) ⟨_,rfl⟩ nf
      (fun _ hu => A.vanish mF hu x) ⟨_,rfl⟩ ?_
    exact fun _ hu => A.vanish mG (ker.le hu) y
  obtain ⟨c,hc⟩ := Submodule.mem_span_singleton.mp
    (line.le (sub (show G x ∈ G.range from ⟨_,rfl⟩)))
  let H := G - c • F
  have mH : H ∈ fullMaps a η := (fullMaps a η).sub_mem mG ((fullMaps a η).smul_mem c mF)
  have hx : x ∈ H.ker := LinearMap.mem_ker.mpr (sub_eq_zero.mpr hc.symm)
  refine Submodule.mem_span_singleton.mpr ⟨c,Eq.symm (sub_eq_zero.mp ?_)⟩
  apply LinearMap.ext
  intro y
  change H y = 0
  have mem : H y ∈ F.range := F.range.sub_mem (sub ⟨y,rfl⟩) (F.range.smul_mem c ⟨y,rfl⟩)
  obtain ⟨w,hw⟩ := mem
  apply A.inj
  rw [map_zero]
  apply LinearMap.ext
  intro z
  obtain ⟨t,ht⟩ := Submodule.mem_span_singleton.mp
    (line.le (show F z ∈ F.range from ⟨_,rfl⟩))
  have first : forms a η d (F w) z = forms a η d (F z) w := (A.full mF).swap _ trivial _ trivial
  have next : forms a η d (F x) w = forms a η d (F w) x := (A.full mF).swap _ trivial _ trivial
  rw [← hw,first,← ht,map_smul,LinearMap.smul_apply,next,hw,A.vanish mH hx,smul_zero]
  rfl

omit [IsAlgClosed K] A in
theorem sum_small (low : finrank K F.range ≤ 1) (other : finrank K G.range ≤ 1)
    (fi : Function.Injective M) (third : finrank K (F+G-t • M).range ≤ 1) :
    finrank K (F+G).range ≤ 1 := by
  by_cases tn : t = 0
  · rwa [tn,zero_smul,sub_zero] at third
  let H := F+G-t • M
  let W := F.range ⊔ G.range ⊔ H.range
  have sub : M.range ≤ W := by
    rintro _ ⟨x,rfl⟩
    apply (W.smul_mem_iff tn).mp
    have add : F x + G x ∈ W := Submodule.mem_sup_left
      (Submodule.add_mem_sup ⟨x,rfl⟩ ⟨x,rfl⟩)
    have last : H x ∈ W := Submodule.mem_sup_right (show H x ∈ H.range from ⟨_,rfl⟩)
    have diff := W.sub_mem add last
    unfold H at diff
    rwa [LinearMap.sub_apply,LinearMap.add_apply,LinearMap.smul_apply,sub_sub_cancel] at diff
  have cap := Submodule.finrank_mono sub
  rw [LinearMap.finrank_range_of_inj fi,show finrank K (V K) = 4 by simp [V]] at cap
  have u := Submodule.finrank_sup_add_finrank_inf_eq F.range G.range
  have v := Submodule.finrank_sup_add_finrank_inf_eq (F.range ⊔ G.range) H.range
  change finrank K H.range ≤ 1 at third
  unfold W at cap
  omega

theorem choose_shift (mF : F ∈ fullMaps a η) (fi : Function.Injective F) :
    ∃ G ∈ fullMaps a η, ∀ t : K, 2 ≤ finrank K (G - t • F).range := by
  by_contra! all
  let D := fullMaps a η
  have big : 3 ≤ finrank K D := A.many
  have fn : F ≠ 0 := by
    intro e
    have dim := LinearMap.finrank_range_of_inj fi
    rw [e,LinearMap.range_zero,finrank_bot,show finrank K (V K) = 4 by simp [V]] at dim
    contradiction
  have find (W : Submodule K (Maps K)) (few : finrank K W ≤ 2) (fw : F ∈ W) :
      ∃ G ∈ D, G ∉ W ∧ finrank K G.range = 1 := by
    have no : ¬ D ≤ W := fun sub => (show ¬ (3:ℕ) ≤ 2 by decide)
      ((big.trans (Submodule.finrank_mono sub)).trans few)
    obtain ⟨X,hX,out⟩ := Set.not_subset.mp no
    obtain ⟨s,hs⟩ := all _ hX
    have ne : X - s • F ∉ W := fun h => out ((W.sub_mem_iff_left (W.smul_mem s fw)).mp h)
    have nz : X - s • F ≠ 0 := fun e => ne (e ▸ W.zero_mem)
    exact ⟨_,D.sub_mem hX (D.smul_mem s mF),ne,le_antisymm (Nat.le_of_lt_succ hs)
      (Submodule.one_le_finrank_iff.mpr (mt LinearMap.range_eq_bot.mp nz))⟩
  obtain ⟨X,mX,out,dX⟩ := find (Submodule.span K {F})
    (by rw [finrank_span_singleton fn];decide) (Submodule.subset_span (Set.mem_singleton _))
  obtain ⟨Y,mY,no,dY⟩ := find (Submodule.span K {F} ⊔ Submodule.span K {X})
    (by rw [Submodule.finrank_sup_span_singleton out,finrank_span_singleton fn])
    (Submodule.mem_sup_left (Submodule.subset_span (Set.mem_singleton _)))
  obtain ⟨t,ht⟩ := all (X+Y) (D.add_mem mX mY)
  exact no (Submodule.mem_sup_right
    (A.parallel mX mY dX dY (sum_small dX.le dY.le fi (Nat.le_of_lt_succ ht))))

end FourRows
end
end Length39.Three
#print axioms Length39.Three.FourRows.choose_shift

/-! In a concise symmetric cubic, a general contraction is injective
on any prescribed plane. -/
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


theorem line_square (sym : ∀ x y, x ⬝ᵥ F y = y ⬝ᵥ F x)
    (ln : l ≠ 0) (sub : F.range ≤ Submodule.span K {l}) :
    F ∈ Submodule.span K {sqForm l} := by
  obtain ⟨v,hv⟩ := exists_dotProduct_eq_one _ ln
  obtain ⟨c,hc⟩ := sq_unique sym v (show v ∈ (⊤ : Submodule K (V K)) from trivial)
    ((dotProduct_comm _ _).trans_ne (hv.trans_ne one_ne_zero)) (fun y _ => sub ⟨y,rfl⟩)
  exact Submodule.mem_span_singleton.mpr ⟨c,LinearMap.ext fun y => (hc y trivial).symm⟩

theorem Cubical.regular_plane (B : Cubical L ⊤ U) (C : Concise L)
    (inj : Function.Injective U) (low : finrank K P ≤ 2) :
    ∃ x : V K, Function.Injective ((U x).domRestrict P) := by
  by_contra! bad
  have sub (x : V K) : U x ∈ L := B.sub ⟨x,trivial,rfl⟩
  have pick (x : V K) : ∃ y ∈ P, y ≠ 0 ∧ U x y = 0 := by
    obtain ⟨y,hy,yn⟩ := ((U x).domRestrict P).ker.ne_bot_iff.mp
      (mt LinearMap.ker_eq_bot.mp (bad x))
    exact ⟨y.val,y.property,fun h => yn (Subtype.ext h),hy⟩
  have small (x : V K) : finrank K (P.map (U x)) ≤ 1 := by
    obtain ⟨y,hy,yn,e⟩ := pick x
    have pos : 1 ≤ finrank K (P ⊓ (U x).ker : Submodule K _) :=
      Submodule.one_le_finrank_iff.mpr ((Submodule.ne_bot_iff _).mpr ⟨y,⟨hy,e⟩,yn⟩)
    have := count_kernel (U x) P
    omega
  have active (y : V K) (yn : y ≠ 0) : ∃ v : V K, U v y ≠ 0 := by
    by_contra! zero
    exact yn (inj ((show U y = 0 by
      apply LinearMap.ext
      intro v
      exact (B.swap _ trivial _ trivial).trans (zero v)).trans (map_zero _).symm))
  obtain ⟨z,hz,zn,_⟩ := pick 0
  obtain ⟨x,nz⟩ := active z zn
  obtain ⟨y,hy,yn,xy⟩ := pick x
  let l := U x z
  have act (v : V K) (vy : U v y ≠ 0) :
      P.map (U v) = Submodule.span K {l} := by
    have eq : P.map (U (x+v)) = P.map (U v) := lines_equal (small _) (small _)
      ⟨y,hy,by rw [map_add,LinearMap.add_apply,xy,zero_add]⟩ ⟨y,hy,rfl⟩ vy
    have add := eq.le (show U (x+v) z ∈ P.map (U (x+v)) from ⟨z,hz,rfl⟩)
    rw [map_add,LinearMap.add_apply] at add
    exact line_factor _ (small _) (((P.map (U v)).add_mem_iff_left
      (show U v z ∈ P.map (U v) from ⟨z,hz,rfl⟩)).mp add) nz
  have all (w : V K) (hw : w ∈ P) : U w ∈ Submodule.span K {sqForm l} := by
    apply line_square (C.sym _ (sub w)) nz
    rintro _ ⟨v,rfl⟩
    rw [B.swap w trivial v trivial]
    by_cases vy : U v y = 0
    · obtain ⟨p,py⟩ := active y yn
      have plus := act (v+p) (by rw [map_add,LinearMap.add_apply,vy,zero_add];exact py)
      have h := plus.le (show U (v+p) w ∈ P.map (U (v+p)) from ⟨w,hw,rfl⟩)
      rw [map_add,LinearMap.add_apply] at h
      exact ((Submodule.span K {l}).add_mem_iff_left
        (show U p w ∈ Submodule.span K {l} from (act _ py).le ⟨w,hw,rfl⟩)).mp h
    exact (act _ vy).le ⟨w,hw,rfl⟩
  have ne : U y ≠ 0 := fun e => yn (inj (e.trans (map_zero _).symm))
  have eq := line_factor _ (finrank_span_singleton (sq_nonzero nz)).le (all y hy) ne
  obtain ⟨t,ht⟩ := Submodule.mem_span_singleton.mp (eq.le (all z hz))
  exact nz (by rw [B.swap x trivial z trivial,← ht,LinearMap.smul_apply,
    B.swap y trivial x trivial,xy,smul_zero])

theorem Cubical.avoid_finite [Infinite K] (B : Cubical L ⊤ U) (C : Concise L)
    (inj : Function.Injective U) (D : K → Submodule K (V K))
    (low : ∀ t, finrank K (D t) ≤ 2) {E : Set K} (finite : E.Finite)
    {W : Set (V K)} (op : OpenLine K W) (ne : W.Nonempty) :
    ∃ x ∈ W, ∀ t ∈ E, Function.Injective ((U x).domRestrict (D t)) := by
  induction E,finite using Set.Finite.induction_on generalizing W with
  | empty =>
    obtain ⟨x,hx⟩ := ne
    exact ⟨x,hx,fun t ht => False.elim ht⟩
  | @insert t E _ _ ih =>
    let T := (LinearMap.lcomp K (V K) (D t).subtype).comp U
    let X := {x | finrank K (T x).ker ≤ 0}
    have openX : OpenLine K X := kernel_open T 0
    obtain ⟨y,hy⟩ := B.regular_plane C inj (low t)
    have live : X.Nonempty := by
      refine ⟨y,?_⟩
      change finrank K ((U y).domRestrict (D t)).ker ≤ 0
      rw [LinearMap.ker_eq_bot.mpr hy,finrank_bot]
    obtain ⟨x,⟨hx,cost⟩,good⟩ := ih (op.inter openX) (meet_open _ _ op openX ne live)
    refine ⟨x,hx,?_⟩
    intro s hs
    rcases Set.mem_insert_iff.mp hs with eq | mem
    · subst s
      exact LinearMap.ker_eq_bot.mp (Submodule.finrank_eq_zero.mp (Nat.eq_zero_of_le_zero cost))
    exact good s mem

end
end Length39.Three
#print axioms Length39.Three.Cubical.avoid_finite

/-! An elementary Hessian argument in four variables. The kernel of
each contraction is invariant under shifts, hence if nontrivial meets
one of the finitely many small eigenspaces. -/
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


theorem Cubical.stable (B : Cubical L ⊤ U) (C : Concise L)
    (shift : Cubical L ⊤ (U.comp M)) (x y : V K) (xy : y ∈ (U x).ker) :
    M y ∈ (U x).ker := by
  have sub (x) : U x ∈ L := B.sub ⟨x,trivial,rfl⟩
  have swap (x y) : U x y = U y x := B.swap _ trivial _ trivial
  have move (x y) : U (M x) y = U (M y) x := shift.swap _ trivial _ trivial
  apply LinearMap.mem_ker.mpr
  apply dotProduct_eq_zero_iff.mp
  intro z
  rw [dotProduct_comm,swap x _,move y x,C.sym _ (sub _),move x z,
      swap (M z) x,C.sym _ (sub x),LinearMap.mem_ker.mp xy,dotProduct_zero]

theorem Cubical.hessian [IsAlgClosed K] (B : Cubical L ⊤ U) (C : Concise L)
    (inj : Function.Injective U) (shift : Cubical L ⊤ (U.comp M))
    (low : ∀ t : K, finrank K (End.eigenspace M t) ≤ 2) :
    ∃ x : V K, Function.Injective (U x) := by
  obtain ⟨v,vn⟩ := exists_ne (0 : V K)
  obtain ⟨x,_,ok⟩ := B.avoid_finite C inj (End.eigenspace M) low
    (End.finite_hasEigenvalue M) (outside_open ⊥) ⟨v,vn⟩
  refine ⟨x,?_⟩
  by_contra bad
  let H := (U x).ker
  let _ : Nontrivial H := Submodule.nontrivial_iff_ne_bot.mpr (mt LinearMap.ker_eq_bot.mp bad)
  let R : End K H := M.restrict (B.stable C shift x)
  obtain ⟨t,ht⟩ := End.exists_eigenvalue R
  obtain ⟨y,hy⟩ := ht.exists_hasEigenvector
  have mem : y.val ∈ End.eigenspace M t :=
    End.mem_eigenspace_iff.mpr (congrArg Subtype.val hy.apply_eq_smul)
  have h : End.HasEigenvector M t y.val := ⟨mem,fun e => hy.2 (Subtype.ext e)⟩
  have e : (⟨y.val,mem⟩ : End.eigenspace M t) = 0 :=
    ok t (End.hasEigenvalue_of_hasEigenvector h)
      ((show ((U x).domRestrict (End.eigenspace M t)) ⟨y.val,mem⟩ = 0 from y.property).trans
        (map_zero _).symm)
  exact h.2 (congrArg Subtype.val e)

namespace FourRows
variable [IsAlgClosed K] (A : FourRows a η S d)
include A

theorem hessian : ∃ x : V K, Function.Injective (Cubic.matrix a η d x).mulVecLin := by
  obtain ⟨F,mF,fi⟩ := A.invertible
  obtain ⟨G,mG,high⟩ := A.choose_shift mF fi
  have onto := LinearMap.injective_iff_surjective.mp fi
  let E := LinearEquiv.ofBijective F ⟨fi,onto⟩
  let M := E.symm.toLinearMap.comp G
  have eq : F.comp M = G := LinearMap.ext fun x => E.apply_symm_apply (G x)
  have low (t : K) : finrank K (End.eigenspace M t) ≤ 2 := by
    have sub : End.eigenspace M t ≤ (G-t • F).ker := by
      intro x hx
      rw [LinearMap.mem_ker,LinearMap.sub_apply,LinearMap.smul_apply,← eq,
        LinearMap.comp_apply,End.mem_eigenspace_iff.mp hx,map_smul,sub_self]
    have dim := (G-t • F).finrank_range_add_finrank_ker
    rw [show finrank K (V K) = 4 by simp [V]] at dim
    have hi := high t
    exact (Submodule.finrank_mono sub).trans (by omega)
  have sh : Cubical (forms a η d).range ⊤ (((forms a η d).comp F).comp M) := by
    rw [LinearMap.comp_assoc,eq]
    exact A.full mG
  obtain ⟨x,hx⟩ := (A.full mF).hessian A.system (A.inj.comp fi) sh low
  refine ⟨x,LinearMap.injective_iff_surjective.mpr (LinearMap.range_eq_top.mp ?_)⟩
  rw [← atPoint_eq,A.Hess_image mF onto]
  exact LinearMap.range_eq_top.mpr (LinearMap.injective_iff_surjective.mp hx)

end FourRows
end
end Length39.Three
#print axioms Length39.Three.FourRows.hessian
