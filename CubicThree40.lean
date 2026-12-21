module

public import LineLimit40

@[expose] public section

/-! Regard a column map through its family of scalar quadrics.
The symmetry in the two arguments is valid also on projected hyperplanes. -/
namespace Length39.Three
open Matrix Module MMRank Projection44 Rank38 Square39 Moving39 Rank344 Five39 High39
open High39.Last Length39.Small
noncomputable section
variable {K I : Type*} [Field K] [Fintype I]
variable {a : Square K I} {η f u v : V K} {S : Set (V K)} {n : ℕ}
variable {F G : Maps K} {J : Chart K} {R : Test K} {c : I → Kˣ}

abbrev Family (K : Type*) [Field K] := V K →ₗ[K] Maps K
abbrev atPoint (L : Submodule K (Maps K)) (x : V K) :=
  L.map (LinearMap.applyₗ x)
abbrev pin (L : Submodule K (Maps K)) (l : V K) :=
  ⨅ Q : L, (Submodule.span K {l}).comap Q.val

structure Concise (L : Submodule K (Maps K)) : Prop where
  sym : ∀ Q ∈ L, ∀ x y, x ⬝ᵥ Q y = y ⬝ᵥ Q x
  live : ∀ x, x ≠ 0 → ∃ Q ∈ L, Q x ≠ 0

structure Cubical (L : Submodule K (Maps K)) (P : Submodule K (V K))
    (U : Family K) : Prop where
  sub : P.map U ≤ L
  swap : ∀ x ∈ P, ∀ y ∈ P, U x y = U y x

variable {L : Submodule K (Maps K)} {P : Submodule K (V K)}
    {T U : Family K} {x y l : V K} {d : Rank344.D a η}

theorem mem_pin : x ∈ pin L l ↔ atPoint L x ≤ Submodule.span K {l} := by
  rw [pin,Submodule.mem_iInf]
  constructor
  · rintro h _ ⟨Q,hQ,rfl⟩
    exact h ⟨Q,hQ⟩
  intro h Q
  exact h ⟨Q.val,Q.property,rfl⟩

theorem atPoint_eq (d : Rank344.D a η) (x : V K) :
    atPoint (forms a η d).range x = (Cubic.matrix a η d x).mulVecLin.range := by
  rw [atPoint,← LinearMap.range_comp]
  rfl

namespace Boundary
variable (A : Boundary a η S)
include A

theorem concise [IsAlgClosed K] (rect : RectBound K 3 33) (dn : d ≠ 0) :
    Concise (forms a η d).range := by
  refine ⟨?_,fun _ xn => A.no_radical rect dn xn⟩
  rintro _ ⟨y,rfl⟩
  exact forms_sym A.data.win.prep.hη d y

theorem column_full (dn : d ≠ 0) (mF : F ∈ fullMaps a η) (P : Submodule K (V K)) :
    Cubical (forms a η d).range P ((forms a η d).comp F) := by
  refine ⟨?_,?_⟩
  · rintro _ ⟨x,_,rfl⟩
    exact ⟨_,rfl⟩
  intro x _ y _
  apply sub_eq_zero.mp
  apply dotProduct_eq_zero_iff.mp
  intro v
  have mem : Cubic.matrix a η d v ∈ Rank344.Phys a η := by rw [A.full_form dn];exact ⟨_,rfl⟩
  have e := full_sym A.data.win.prep.hη mF _ mem y x
  rw [Cubic.symmetric a η A.data.win.prep.hη d y v,
    Cubic.symmetric a η A.data.win.prep.hη d x v] at e
  rw [dotProduct_comm,dotProduct_sub,LinearMap.comp_apply,LinearMap.comp_apply,forms_apply,forms_apply,dotProduct_mulVec,dotProduct_mulVec,e,sub_self]

end Boundary

theorem column_partial {z : I → K} (d : Rank344.D a η) (hz : z ∈ atZ a η f) (y : V K) :
    Cubical (forms a η d).range (coordinateHyperplane f)
      ((forms a η d).comp (column a η z y)) := by
  refine ⟨?_,?_⟩
  · rintro _ ⟨x,_,rfl⟩
    exact ⟨_,rfl⟩
  intro x hx v hv
  change Cubic.matrix a η d v *ᵥ (block a η z x *ᵥ y) =
    Cubic.matrix a η d x *ᵥ (block a η z v *ᵥ y)
  rw [mulVec_mulVec,mulVec_mulVec,Second.switch d hz v x hv hx]

theorem lines_equal {X : Type*} [AddCommGroup X] [Module K X] {P Q : Submodule K X}
    [FiniteDimensional K P] [FiniteDimensional K Q] {x : X}
    (hp : finrank K P ≤ 1) (hq : finrank K Q ≤ 1) (xp : x ∈ P) (xq : x ∈ Q) (xn : x ≠ 0) :
    P = Q := by
  have e (M : Submodule K X) [FiniteDimensional K M] (d : finrank K M ≤ 1) (hx : x ∈ M) :
      Submodule.span K {x} = M := Submodule.eq_of_le_of_finrank_le
    (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hx)) (by rw [finrank_span_singleton xn];exact d)
  exact (e P hp xp).symm.trans (e Q hq xq)

namespace Cubical
variable (B : Cubical L P U)
include B

theorem add (A : Cubical L P T) : Cubical L P (U+T) := by
  constructor
  · rintro _ ⟨u,hu,rfl⟩
    exact L.add_mem (B.sub ⟨u,hu,rfl⟩) (A.sub ⟨u,hu,rfl⟩)
  intro x hx y hy
  simp only [LinearMap.add_apply,B.swap x hx y hy,A.swap x hx y hy]

theorem shared (A : Cubical L P T)
    (free : ∀ Q ∈ L, (∀ x ∈ P, Q x = 0) → Q = 0)
    (live : 1 ≤ finrank K (P.map U))
    (other : finrank K (P.map T) ≤ 1) (sum : finrank K (P.map (U+T)) ≤ 1) :
    P ⊓ U.ker ≤ T.ker := by
  intro x hx
  apply LinearMap.mem_ker.mpr
  by_contra nz
  have e : P.map (U+T) = P.map T := lines_equal sum other
    ⟨x,hx.1,by rw [LinearMap.add_apply,LinearMap.mem_ker.mp hx.2,zero_add]⟩ ⟨x,hx.1,rfl⟩ nz
  have sub : P.map U ≤ P.map T := by
    rintro _ ⟨y,hy,rfl⟩
    have inT : (U+T) y ∈ P.map T := e.le ⟨y,hy,rfl⟩
    have h := (P.map T).sub_mem inT (show T y ∈ P.map T from ⟨_,hy,rfl⟩)
    rwa [LinearMap.add_apply,add_sub_cancel_right] at h
  have eq := Submodule.eq_of_le_of_finrank_le sub (other.trans live)
  apply nz
  apply free _ (A.sub ⟨x,hx.1,rfl⟩)
  intro y hy
  obtain ⟨v,hv,ev⟩ := eq.ge (show T y ∈ P.map T from ⟨_,hy,rfl⟩)
  rw [A.swap x hx.1 y hy,← ev,B.swap v hv x hx.1,LinearMap.mem_ker.mp hx.2]
  rfl

theorem cost (hx : x ∈ P ⊓ U.ker) :
    finrank K (P.map U) + finrank K (atPoint L x) ≤ finrank K L := by
  have sub : P.map U ≤ cutMaps L x := by
    refine le_inf B.sub ?_
    rintro _ ⟨y,hy,rfl⟩
    change U y x = 0
    rw [B.swap y hy x hx.1,LinearMap.mem_ker.mp hx.2]
    rfl
  have cnt : finrank K (atPoint L x) + finrank K (cutMaps L x) = finrank K L :=
    count_kernel (LinearMap.applyₗ x) L
  rw [add_comm,← cnt]
  exact Nat.add_le_add_left (Submodule.finrank_mono sub) _

theorem low (C : Concise L) (tiny : finrank K L = 3) (p : finrank K P = 4) :
    finrank K (P.map U) ≤ 2 := by
  have high := (Submodule.finrank_mono B.sub).trans tiny.le
  have cnt := count_kernel U P
  rw [p] at cnt
  obtain ⟨x,hx,xn⟩ := (P ⊓ U.ker : Submodule K _).ne_bot_iff.mp
    (Submodule.one_le_finrank_iff.mp (by omega))
  obtain ⟨Q,hQ,nz⟩ := C.live x xn
  have pos : 1 ≤ finrank K (atPoint L x) :=
    Submodule.one_le_finrank_iff.mpr ((atPoint L x).ne_bot_iff.mpr ⟨_,⟨Q,hQ,rfl⟩,nz⟩)
  have := B.cost hx
  omega

end Cubical

theorem Cubical.square (B : Cubical L ⊤ U) (C : Concise L) (ln : l ≠ 0)
    (mem : x ∈ pin L l) : U x ∈ Submodule.span K {sqForm l} := by
  obtain ⟨v,hv⟩ := exists_dotProduct_eq_one _ ln
  have vn : l ⬝ᵥ v ≠ 0 := (dotProduct_comm _ _).trans_ne (hv.trans_ne one_ne_zero)
  obtain ⟨s,hs⟩ := sq_unique (C.sym _ (B.sub ⟨x,trivial,rfl⟩)) v
    (show v ∈ (⊤ : Submodule K _) from trivial) vn (by
      intro y _
      rw [B.swap x trivial y trivial]
      exact mem_pin.mp mem ⟨_,B.sub ⟨y,trivial,rfl⟩,rfl⟩)
  exact Submodule.mem_span_singleton.mpr ⟨s,LinearMap.ext fun y => (hs y trivial).symm⟩

end
end Length39.Three
#print axioms Length39.Three.Cubical.shared

/-! A plane of rank-one evaluations with varying left factor. -/
namespace Length39.Three
open Matrix Module MMRank Projection44 Rank38 Square39 Moving39 Rank344 Five39 High39
open High39.Last Length39.Small
noncomputable section
variable {K I : Type*} [Field K] [Fintype I]
variable {a : Square K I} {η f u v : V K} {S : Set (V K)} {n : ℕ}
variable {F G : Maps K} {J : Chart K} {R : Test K} {c : I → Kˣ}

variable {L : Submodule K (Maps K)} {P : Submodule K (V K)}
    {T U : Family K} {x y l : V K} {d : Rank344.D a η}


theorem Concise.no_binary (C : Concise L) (low : finrank K L ≤ 3) (dp : finrank K P = 2)
    (squares : ∀ f ∈ P, sqForm f ∈ L) : False := by
  obtain ⟨x,hx,xn⟩ := (coordinateOrthogonal P).ne_bot_iff.mp
    (Submodule.one_le_finrank_iff.mp (by rw [finrank_coordinateOrthogonal,dp,Fintype.card_fin];decide))
  have all : ∀ f ∈ P, sqForm f ∈ cutMaps L x := by
    intro f hf
    exact ⟨squares f hf,show sqForm f x = 0 by rw [sq_apply,show f ⬝ᵥ x = 0 from hx f hf,zero_smul]⟩
  have hi : 3 ≤ finrank K (cutMaps L x) :=
    (show ∀ n : ℕ, 2*(2+1) ≤ 2*n → 3 ≤ n by omega) _ (square_lower _ dp.ge all)
  have eq : cutMaps L x = L := Submodule.eq_of_le_of_finrank_le inf_le_left (low.trans hi)
  obtain ⟨Q,hQ,nz⟩ := C.live x xn
  exact nz (eq.ge hQ).2

theorem Concise.pinned (C : Concise L) (dim : finrank K L = 3)
    (B : Cubical L ⊤ U) (two : finrank K U.range = 2) :
    ∃ Q : Maps K, finrank K (U.ker.map Q) = 2 ∧ ∀ x ∈ U.ker, x ∈ pin L (Q x) := by
  have sub := B.sub
  rw [← LinearMap.range_eq_map] at sub
  have no : ¬ L ≤ U.range := by
    intro h
    have := Submodule.finrank_mono h
    omega
  obtain ⟨Q,hQ,out⟩ := Set.not_subset.mp no
  have eq : L = U.range ⊔ Submodule.span K {Q} := by
    symm
    apply Submodule.eq_of_le_of_finrank_le (sup_le sub (Submodule.span_le.mpr
      (Set.singleton_subset_iff.mpr hQ)))
    rw [Submodule.finrank_sup_span_singleton out,two,dim]
  have pinQ : ∀ x ∈ U.ker, x ∈ pin L (Q x) := by
    intro x hx
    apply mem_pin.mpr
    rintro _ ⟨R,hR,rfl⟩
    rw [eq] at hR
    obtain ⟨_,⟨v,rfl⟩,Y,hY,rfl⟩ := Submodule.mem_sup.mp hR
    obtain ⟨c,rfl⟩ := Submodule.mem_span_singleton.mp hY
    apply Submodule.mem_span_singleton.mpr
    exact ⟨c,by
      change c • Q x = (U v + c • Q) x
      rw [LinearMap.add_apply,LinearMap.smul_apply,B.swap v trivial x trivial,
        LinearMap.mem_ker.mp hx,LinearMap.zero_apply,zero_add]⟩
  have inj : Function.Injective (Q.domRestrict U.ker) := by
    apply (injective_iff_map_eq_zero _).mpr
    rintro ⟨x,hx⟩ zero
    apply Subtype.ext
    change x = 0
    by_contra xn
    obtain ⟨F,hF,nz⟩ := C.live x xn
    have mem : F x ∈ Submodule.span K {Q x} := mem_pin.mp (pinQ x hx) ⟨F,hF,rfl⟩
    exact nz (by rw [show Q x = 0 from zero,Submodule.span_singleton_eq_bot.mpr rfl] at mem;exact mem)
  refine ⟨Q,?_,pinQ⟩
  rw [← LinearMap.range_domRestrict,LinearMap.finrank_range_of_inj inj]
  have d := U.finrank_range_add_finrank_ker
  rw [show finrank K (V K) = 4 by simp [V]] at d
  omega

theorem sq_cancellation (xn : x ≠ 0) (out : y ∉ Submodule.span K {x})
    (t u v : K) (eq : t • sqForm x + u • sqForm y = v • sqForm (x+y)) : t = 0 := by
  obtain ⟨w,wy,off⟩ := separate_row _ _ out
  have wx : x ⬝ᵥ w = 0 := off _ (Submodule.subset_span (Set.mem_singleton _))
  have eq' := DFunLike.congr_fun eq w
  rw [LinearMap.add_apply,LinearMap.smul_apply,LinearMap.smul_apply,LinearMap.smul_apply,
    sq_apply,sq_apply,sq_apply,wx,zero_smul,smul_zero,zero_add,add_dotProduct,wx,zero_add] at eq'
  have sub : x ∉ Submodule.span K {y} := by
    intro h
    obtain ⟨c,rfl⟩ := Submodule.mem_span_singleton.mp h
    have nc : c ≠ 0 := fun h => xn (by rw [h,zero_smul])
    exact out (Submodule.mem_span_singleton.mpr ⟨c⁻¹,inv_smul_smul₀ nc y⟩)
  obtain ⟨p,px,op⟩ := separate_row _ _ sub
  have py := op _ (Submodule.subset_span (Set.mem_singleton _))
  have e := congrArg (· ⬝ᵥ p) eq'
  rw [smul_dotProduct,smul_dotProduct,smul_dotProduct,smul_dotProduct,
    add_dotProduct,py,add_zero,smul_zero,smul_zero,smul_eq_mul,smul_eq_mul] at e
  have vz := (mul_eq_zero.mp e.symm).resolve_right (mul_ne_zero wy px)
  have e' := DFunLike.congr_fun eq p
  rw [LinearMap.add_apply,LinearMap.smul_apply,LinearMap.smul_apply,vz,zero_smul,
    LinearMap.zero_apply,sq_apply,sq_apply,py,zero_smul,smul_zero,add_zero] at e'
  exact (smul_eq_zero.mp e').resolve_right (smul_ne_zero px xn)

theorem pinned_annihilate (C : Concise L) (B : Cubical L ⊤ U)
    {Q : Maps K} (dim : finrank K (P.map Q) = 2)
    (fixed : ∀ x ∈ P, x ∈ pin L (Q x)) : P ≤ U.ker := by
  have nz (x : V K) (hx : x ∈ P) (xn : x ≠ 0) : Q x ≠ 0 := by
    intro e
    obtain ⟨F,hF,ne⟩ := C.live x xn
    have m : F x ∈ Submodule.span K {Q x} := mem_pin.mp (fixed x hx) ⟨F,hF,rfl⟩
    exact ne (by rw [e,Submodule.span_singleton_eq_bot.mpr rfl] at m;exact m)
  intro x hx
  by_cases xn : x = 0
  · rw [xn];exact Submodule.zero_mem _
  have qx := nz x hx xn
  have no : ¬ P.map Q ≤ Submodule.span K {Q x} := by
    intro h
    have := Submodule.finrank_mono h
    rw [dim,finrank_span_singleton qx] at this
    contradiction
  obtain ⟨_,⟨y,hy,rfl⟩,out⟩ := Set.not_subset.mp no
  have qy : Q y ≠ 0 := fun e => out (e ▸ Submodule.zero_mem _)
  have qs : Q (x+y) ≠ 0 := by
    intro e
    rw [map_add] at e
    exact out (Submodule.mem_span_singleton.mpr ⟨-1,by rw [neg_one_smul];exact (neg_eq_of_add_eq_zero_right e)⟩)
  obtain ⟨t,tx⟩ := Submodule.mem_span_singleton.mp (B.square C qx (fixed _ hx))
  obtain ⟨u,uy⟩ := Submodule.mem_span_singleton.mp (B.square C qy (fixed _ hy))
  obtain ⟨v,vs⟩ := Submodule.mem_span_singleton.mp (B.square C qs (fixed _ (P.add_mem hx hy)))
  have zero := sq_cancellation qx out t u v (by rw [tx,uy,← map_add,← map_add,vs])
  exact LinearMap.mem_ker.mpr (tx.symm.trans (by rw [zero,zero_smul]))

end
end Length39.Three
#print axioms Length39.Three.pinned_annihilate

/-! On three rows a full cubic family has rank at most one. -/
namespace Length39.Three
open Matrix Module MMRank Projection44 Rank38 Square39 Moving39 Rank344 Five39 High39
open High39.Last Length39.Small
noncomputable section
variable {K I : Type*} [Field K] [Fintype I]
variable {a : Square K I} {η f u v : V K} {S : Set (V K)} {n : ℕ}
variable {F G : Maps K} {J : Chart K} {R : Test K} {c : I → Kˣ}

variable {L : Submodule K (Maps K)} {P : Submodule K (V K)}
    {T U : Family K} {x y l : V K} {d : Rank344.D a η}

namespace Boundary
variable [IsAlgClosed K] (A : Boundary a η S)
include A

omit [IsAlgClosed K] A in
theorem annih_dim (three : finrank K (rowSpace a η) = 3) :
    finrank K (annih a η) = 1 := by
  rw [annih,finrank_coordinateOrthogonal,Fintype.card_fin,three]

theorem cubic_small (rect : RectBound K 3 33) (dn : d ≠ 0)
    (three : finrank K (rowSpace a η) = 3)
    (B : Cubical (forms a η d).range ⊤ U) : finrank K U.range ≤ 1 := by
  let M := (forms a η d).range
  have C := A.concise rect dn
  have dim : finrank K M = 3 := (A.forms_dim dn).trans three
  have two := B.low C dim (by rw [finrank_top];simp [V])
  rw [← LinearMap.range_eq_map] at two
  by_contra! bad
  have eq : finrank K U.range = 2 := by omega
  obtain ⟨Q,dq,pinQ⟩ := C.pinned dim B eq
  by_cases var : finrank K (fullZ a η) ≤ 2
  · apply C.no_binary dim.le dq
    rintro _ ⟨x,hx,rfl⟩
    by_cases e : Q x = 0
    · simp [e,sqForm]
    have xn : x ≠ 0 := fun h => e (by rw [h,map_zero])
    have low := mem_pin.mp (pinQ _ hx)
    rw [atPoint_eq] at low
    exact (A.special_square var dn xn e three.ge low).2
  have j := A.dim
  have cap : finrank K U.ker ≤ 1 := by
    apply full_line_limit A.data.win.prep (by omega) (annih_dim three)
    intro F mF x hx
    rw [← A.forms_ker dn]
    exact pinned_annihilate C (A.column_full dn mF ⊤) dq pinQ hx
  have d := U.finrank_range_add_finrank_ker
  rw [show finrank K (V K) = 4 by simp [V]] at d
  omega

omit [IsAlgClosed K] in
theorem some_column (dn : d ≠ 0) (three : finrank K (rowSpace a η) = 3) :
    ∃ F ∈ fullMaps a η, (forms a η d).comp F ≠ 0 := by
  obtain ⟨F,mF,nF⟩ := Three.full_outside A.data.win.prep A.pos (annih_dim three)
  refine ⟨F,mF,?_⟩
  intro zero
  apply nF
  apply LinearMap.ext
  intro x
  apply (Submodule.Quotient.mk_eq_zero (annih a η)).mpr
  change F x ∈ annih a η
  rw [← A.forms_ker dn]
  exact DFunLike.congr_fun zero x

theorem three_variable (rect : RectBound K 3 33) (dn : d ≠ 0)
    (three : finrank K (rowSpace a η) = 3) : finrank K (fullZ a η) ≤ 2 := by
  obtain ⟨F,mF,nF⟩ := A.some_column dn three
  let U := (forms a η d).comp F
  have sym := A.column_full dn mF ⊤
  have live : 1 ≤ finrank K ((⊤ : Submodule K (V K)).map U) := by
    rw [← LinearMap.range_eq_map]
    exact Submodule.one_le_finrank_iff.mpr (mt LinearMap.range_eq_bot.mp nF)
  have low (W : Family K) (B : Cubical (forms a η d).range ⊤ W) :
      finrank K ((⊤ : Submodule K (V K)).map W) ≤ 1 := by
    rw [← LinearMap.range_eq_map]
    exact A.cubic_small rect dn three B
  by_contra! short
  have j := A.dim
  have cap : finrank K U.ker ≤ 1 := by
    apply full_line_limit A.data.win.prep (by omega) (annih_dim three)
    intro G mG x hx
    have ok := A.column_full dn mG ⊤
    have e := sym.shared ok (fun _ _ h => LinearMap.ext fun z => h z trivial)
      live (low _ ok) (low _ (sym.add ok))
    rw [← A.forms_ker dn]
    exact e ⟨trivial,hx⟩
  have tiny : finrank K U.range ≤ 1 := A.cubic_small rect dn three sym
  have du := U.finrank_range_add_finrank_ker
  rw [show finrank K (V K) = 4 by simp [V]] at du
  omega

end Boundary

theorem Cubical.one_square (C : Concise L) (B : Cubical L ⊤ U)
    (low : finrank K U.range ≤ 1) (nz : U ≠ 0) :
    ∃ l : V K, l ≠ 0 ∧ sqForm l ∈ L := by
  obtain ⟨Q,hQ,nQ⟩ := U.range.ne_bot_iff.mp (mt LinearMap.range_eq_bot.mp nz)
  obtain ⟨x,ex⟩ := hQ
  have hQ : Q ∈ U.range := ⟨x,ex⟩
  have sub := B.sub
  rw [← LinearMap.range_eq_map] at sub
  have le : Q.range ≤ U.range.map (LinearMap.applyₗ x) := by
    rintro _ ⟨y,rfl⟩
    exact ⟨_,⟨y,rfl⟩,by rw [← ex];exact B.swap _ trivial _ trivial⟩
  have small := (Submodule.finrank_mono le).trans
    ((Submodule.finrank_map_le _ _).trans low)
  obtain ⟨l,m,nl⟩ := Q.range.ne_bot_iff.mp (mt LinearMap.range_eq_bot.mp nQ)
  have eq : Q.range = Submodule.span K {l} :=
    lines_equal small (finrank_span_singleton nl).le m
      (Submodule.subset_span (Set.mem_singleton _)) nl
  obtain ⟨v,hv⟩ := exists_dotProduct_eq_one _ nl
  obtain ⟨s,hs⟩ := sq_unique (C.sym Q (sub hQ)) v
    (show v ∈ (⊤ : Submodule K _) from trivial) ((dotProduct_comm _ _).trans_ne
      (hv.trans_ne one_ne_zero)) (by intro y _;exact eq.le ⟨y,rfl⟩)
  have se : Q = s • sqForm l := LinearMap.ext fun y => hs y trivial
  have sn : s ≠ 0 := fun z => nQ (se.trans (by rw [z,zero_smul]))
  exact ⟨l,nl,(L.smul_mem_iff sn).mp (se ▸ sub hQ)⟩

abbrev NoTwo (L : Submodule K (Maps K)) :=
  ∀ U : Family K, Cubical L ⊤ U → finrank K U.range ≤ 1

theorem sq_cubical (m : sqForm l ∈ L) :
    Cubical L ⊤ (simple K (Maps K) l (sqForm l)) := by
  constructor
  · rintro _ ⟨x,_,rfl⟩
    exact L.smul_mem _ m
  intro x _ y _
  rw [simple_apply,simple_apply,LinearMap.smul_apply,LinearMap.smul_apply,
    sq_apply,sq_apply,smul_comm]

theorem sq_unique_line (cap : NoTwo L) (ln : l ≠ 0) (lm : sqForm l ∈ L)
    (fy : sqForm y ∈ L) : y ∈ Submodule.span K {l} := by
  by_contra out
  have yn : y ≠ 0 := fun e => out (e ▸ Submodule.zero_mem _)
  obtain ⟨x,xn,xl⟩ := separate_row _ _ out
  let U := simple K (Maps K) l (sqForm l)
  let T := simple K (Maps K) y (sqForm y)
  have pos : 1 ≤ finrank K ((⊤ : Submodule K (V K)).map U) := by
    obtain ⟨v,hv⟩ := exists_dotProduct_eq_one _ ln
    apply Submodule.one_le_finrank_iff.mpr
    exact (Submodule.ne_bot_iff _).mpr ⟨sqForm l,⟨v,trivial,by
      rw [show U v = (l ⬝ᵥ v) • sqForm l from rfl,dotProduct_comm,hv,one_smul]⟩,sq_nonzero ln⟩
  have lo (W : Family K) (B : Cubical L ⊤ W) :
      finrank K ((⊤ : Submodule K (V K)).map W) ≤ 1 := by
    rw [← LinearMap.range_eq_map]
    exact cap _ B
  have sub := (sq_cubical lm).shared (sq_cubical fy)
    (fun _ _ h => LinearMap.ext fun z => h z trivial)
    pos (lo T (sq_cubical fy)) (lo _ ((sq_cubical lm).add (sq_cubical fy)))
  have mem : x ∈ U.ker := LinearMap.mem_ker.mpr (by
    change (l ⬝ᵥ x) • sqForm l = 0
    rw [xl _ (Submodule.subset_span (Set.mem_singleton _)),zero_smul])
  exact smul_ne_zero xn (sq_nonzero yn) (LinearMap.mem_ker.mp (sub ⟨trivial,mem⟩))

end
end Length39.Three
#print axioms Length39.Three.Boundary.cubic_small
#print axioms Length39.Three.Boundary.three_variable
