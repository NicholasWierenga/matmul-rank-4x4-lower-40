module

public import CubicThree40

@[expose] public section

/-! In a concise three-space of quadrics without cubic families of rank
two, the arguments whose evaluations land on a fixed square direction
span at most a line. -/
namespace Length39.Three
open Matrix Module MMRank Projection44 Rank38 Square39 Moving39 Rank344 Five39 High39
open High39.Last Length39.Small
noncomputable section
variable {K I : Type*} [Field K] [Fintype I]
variable {a : Square K I} {η f u v : V K} {S : Set (V K)} {n : ℕ}
variable {F G : Maps K} {J : Chart K} {R : Test K} {c : I → Kˣ}

variable {L : Submodule K (Maps K)} {P : Submodule K (V K)}
    {T U : Family K} {x y l : V K} {d : Rank344.D a η}


theorem Concise.pin_perp (C : Concise L) (ln : l ≠ 0)
    (large : 2 ≤ finrank K (pin L l)) : pin L l ≤ coordinateHyperplane l := by
  let P := pin L l
  let H := coordinateHyperplane l
  have hi := (P ⊔ H).finrank_le
  rw [show finrank K (V K) = 4 by simp [V]] at hi
  have dim : finrank K H = 3 := Nat.add_right_cancel (hyper_dim _ ln)
  have eq := Submodule.finrank_sup_add_finrank_inf_eq P H
  change 2 ≤ finrank K P at large
  obtain ⟨x,hx,xn⟩ := (P ⊓ H : Submodule K _).ne_bot_iff.mp (Submodule.one_le_finrank_iff.mp
    ((show ∀ p h d k : ℕ, p+h = d+k → p ≤ 4 → d ≥ 2 → k = 3 → 1 ≤ h by omega)
      _ _ _ _ eq hi large dim))
  obtain ⟨Q,hQ,nQ⟩ := C.live _ xn
  obtain ⟨t,ht⟩ := Submodule.mem_span_singleton.mp
    (mem_pin.mp (show x ∈ pin L l from hx.1) (show Q x ∈ atPoint L x from ⟨Q,hQ,rfl⟩))
  have tn : t ≠ 0 := fun e => nQ (ht.symm.trans (by rw [e,zero_smul]))
  intro y hy
  obtain ⟨s,hs⟩ := Submodule.mem_span_singleton.mp
    (mem_pin.mp hy (show Q y ∈ atPoint L y from ⟨Q,hQ,rfl⟩))
  have e := C.sym _ hQ y x
  rw [← ht,← hs,dotProduct_smul,dotProduct_smul,dotProduct_comm x l,
    dotProduct_comm y l,show l ⬝ᵥ x = 0 from hx.2,smul_zero,smul_eq_mul] at e
  exact (mul_eq_zero.mp e).resolve_left tn

theorem Concise.corner (C : Concise L) (dim : finrank K L = 3)
    (ln : l ≠ 0) (large : 2 ≤ finrank K (pin L l)) :
    ∃ Q ∈ L, Q ∉ Submodule.span K {sqForm l} ∧
      ∀ x y : V K, l ⬝ᵥ x = 0 → l ⬝ᵥ y = 0 → x ⬝ᵥ Q y = 0 := by
  let H := coordinateHyperplane l
  let P := pin L l
  have sub : P ≤ H := C.pin_perp ln large
  obtain ⟨v,hv,eq⟩ : ∃ v ∈ H, H = P ⊔ Submodule.span K {v} := by
    by_cases yes : H ≤ P
    · exact ⟨0,H.zero_mem,by simp [le_antisymm yes sub]⟩
    obtain ⟨v,hv,out⟩ := Set.not_subset.mp yes
    refine ⟨v,hv,Eq.symm (Submodule.eq_of_le_of_finrank_le
      (sup_le sub (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hv))) ?_)⟩
    have h : finrank K H = 3 := Nat.add_right_cancel (hyper_dim _ ln)
    rw [Submodule.finrank_sup_span_singleton out,h]
    exact Nat.succ_le_succ large
  let D : Maps K →ₗ[K] K := (dotProductBilin K K v).comp (LinearMap.applyₗ v)
  have no : ¬ L ⊓ D.ker ≤ Submodule.span K {sqForm l} := by
    intro h
    have bound := Submodule.finrank_mono h
    rw [finrank_span_singleton (sq_nonzero ln)] at bound
    have dn := count_kernel D L
    have hi := (L.map D).finrank_le
    rw [finrank_self] at hi
    exact (show ∀ i j : ℕ, i ≤ 1 → j ≤ 1 → i+j=3 → False by omega)
      _ _ hi bound (dn.trans dim)
  obtain ⟨Q,hQ,out⟩ := Set.not_subset.mp no
  have vv : v ⬝ᵥ Q v = 0 := hQ.2
  have zero (x y : V K) (hx : x ∈ H) (hy : y ∈ P) : x ⬝ᵥ Q y = 0 := by
    obtain ⟨c,hc⟩ := Submodule.mem_span_singleton.mp
      (mem_pin.mp (show y ∈ pin L l from hy) (show Q y ∈ atPoint L y from ⟨Q,hQ.1,rfl⟩))
    rw [← hc,dotProduct_smul,dotProduct_comm,show l ⬝ᵥ x = 0 from hx,smul_zero]
  refine ⟨Q,hQ.1,out,?_⟩
  intro x y hx hy
  obtain ⟨u,hu,p,hp,ex⟩ := Submodule.mem_sup.mp (eq.le (show x ∈ H from hx))
  obtain ⟨w,hw,r,hr,ey⟩ := Submodule.mem_sup.mp (eq.le (show y ∈ H from hy))
  obtain ⟨s,rfl⟩ := Submodule.mem_span_singleton.mp hp
  obtain ⟨t,rfl⟩ := Submodule.mem_span_singleton.mp hr
  rw [← ey,map_add,dotProduct_add,zero x w hx hw,zero_add,map_smul,dotProduct_smul,
    ← ex,add_dotProduct,C.sym _ hQ.1 u v,zero v u hv hu,zero_add,smul_dotProduct,vv,
    smul_zero,smul_zero]

theorem swap_extend (r : V K) (unit : l ⬝ᵥ r = 1)
    (sym : ∀ x, l ⬝ᵥ x = 0 → ∀ y, U x y = U y x) :
    ∀ x y, U x y = U y x := by
  let D := U - U.flip
  have fac (x : V K) : D x = (l ⬝ᵥ x) • D r := by
    let w := x - (l ⬝ᵥ x) • r
    have hw : l ⬝ᵥ w = 0 := by
      rw [show w = x - (l ⬝ᵥ x) • r from rfl,dotProduct_sub,dotProduct_smul,unit,smul_eq_mul,mul_one,sub_self]
    have eq : D w = 0 := LinearMap.ext fun y => sub_eq_zero.mpr (sym w hw y)
    rw [show w = x - (l ⬝ᵥ x) • r from rfl,map_sub,map_smul,sub_eq_zero] at eq
    exact eq
  have zero : D r = 0 := by
    apply LinearMap.ext
    intro x
    have h : D x r = 0 := by
      rw [fac,LinearMap.smul_apply,show D r r = 0 from sub_self (U r r),smul_zero]
    exact sub_eq_zero.mpr ((sub_eq_zero.mp (show U x r - U r x = 0 from h)).symm)
  intro x y
  apply sub_eq_zero.mp
  change D x y = 0
  rw [fac,zero,smul_zero,LinearMap.zero_apply]

theorem Concise.pin_small (C : Concise L) (dim : finrank K L = 3)
    (ln : l ≠ 0) (lm : sqForm l ∈ L) (cap : NoTwo L) :
    finrank K (pin L l) ≤ 1 := by
  by_contra! large
  obtain ⟨Q,hQ,out,zero⟩ := C.corner dim ln large
  obtain ⟨r,hr⟩ := exists_dotProduct_eq_one _ ln
  let m := Q r
  have lr : l ⬝ᵥ r = 1 := (dotProduct_comm _ _).trans hr
  have val (x : V K) (hx : l ⬝ᵥ x = 0) : Q x = (m ⬝ᵥ x) • l := by
    have sub : Q x ∈ Submodule.span K {l} := by
      by_contra bad
      obtain ⟨p,np,off⟩ := separate_row _ _ bad
      exact np ((dotProduct_comm _ _).trans
        (zero p x (off _ (Submodule.subset_span (Set.mem_singleton _))) hx))
    obtain ⟨c,hc⟩ := Submodule.mem_span_singleton.mp sub
    have e : m ⬝ᵥ x = c := by
      rw [show m = Q r from rfl,dotProduct_comm,C.sym _ hQ x r,← hc,dotProduct_smul,hr,
        smul_eq_mul,mul_one]
    rw [e,hc]
  let T := simple K (Maps K) l Q + simple K (Maps K) m (sqForm l)
  have formula (x : V K) : T x = (l ⬝ᵥ x) • Q + (m ⬝ᵥ x) • sqForm l := rfl
  have B : Cubical L ⊤ T := by
    constructor
    · rintro _ ⟨x,_,rfl⟩
      exact L.add_mem (L.smul_mem _ hQ) (L.smul_mem _ lm)
    have e : ∀ x y, T x y = T y x := by
      apply swap_extend r lr
      intro x hx y
      rw [formula,formula,LinearMap.add_apply,LinearMap.add_apply,
        LinearMap.smul_apply,LinearMap.smul_apply,LinearMap.smul_apply,LinearMap.smul_apply,
        val x hx,sq_apply,sq_apply,hx,zero_smul,zero_add,zero_smul,smul_zero,add_zero,smul_comm]
    exact fun x _ y _ => e x y
  let U := simple K (Maps K) l (sqForm l)
  have pos : 1 ≤ finrank K ((⊤ : Submodule K (V K)).map U) := by
    apply Submodule.one_le_finrank_iff.mpr
    exact (Submodule.ne_bot_iff _).mpr ⟨sqForm l,⟨r,trivial,by
      rw [show U r = (l ⬝ᵥ r) • sqForm l from rfl,lr,one_smul]⟩,sq_nonzero ln⟩
  have lo (W : Family K) (A : Cubical L ⊤ W) :
      finrank K ((⊤ : Submodule K (V K)).map W) ≤ 1 := by
    rw [← LinearMap.range_eq_map]
    exact cap _ A
  have sub := (sq_cubical lm).shared B
    (fun _ _ h => LinearMap.ext fun z => h z trivial)
    pos (lo T B) (lo _ ((sq_cubical lm).add B))
  apply out
  apply sq_kill (C.sym _ hQ) ln
  intro x hx
  have mem : x ∈ U.ker := LinearMap.mem_ker.mpr (by
    change (l ⬝ᵥ x) • sqForm l = 0
    rw [hx,zero_smul])
  have e : T x = 0 := sub ⟨trivial,mem⟩
  rw [formula,hx,zero_smul,zero_add] at e
  rw [val _ hx,(smul_eq_zero.mp e).resolve_right (sq_nonzero ln),zero_smul]

end
end Length39.Three
#print axioms Length39.Three.Concise.pin_small

/-! A generic hyperplane avoids all simple first evaluations when the
row space has dimension three. Every cubic family on that hyperplane
would have rank at most one. -/
namespace Length39.Three
open Matrix Module MMRank Projection44 Rank38 Square39 Moving39 Rank344 Five39 High39
open High39.Last Length39.Small
noncomputable section
variable {K I : Type*} [Field K] [Fintype I]
variable {a : Square K I} {η f u v : V K} {S : Set (V K)} {n : ℕ}
variable {F G : Maps K} {J : Chart K} {R : Test K} {c : I → Kˣ}

variable {L : Submodule K (Maps K)} {P : Submodule K (V K)}
    {T U : Family K} {x y l : V K} {d : Rank344.D a η}


theorem plane_avoids [Infinite K] (op : OpenLine K S) (ne : S.Nonempty)
    (ln : l ≠ 0) (small : finrank K P ≤ 1) :
    ∃ f ∈ S, f ∉ Submodule.span K {l} ∧
      ∀ x ∈ P, f ⬝ᵥ x = 0 → x = 0 := by
  obtain ⟨p,hp⟩ := finrank_le_one_iff.mp small
  have proper : Submodule.span K {l} ≠ ⊤ := by
    intro e
    have d : finrank K (Submodule.span K {l}) = 1 := finrank_span_singleton ln
    rw [e,finrank_top,show finrank K (V K) = 4 by simp [V]] at d
    contradiction
  by_cases pn : p.val = 0
  · obtain ⟨f,hf,out⟩ := op.avoid ne (fun _ : Unit => Submodule.span K {l}) (fun _ => proper)
    refine ⟨f,hf,out (),?_⟩
    intro x hx _
    obtain ⟨t,ht⟩ := hp ⟨x,hx⟩
    exact (show t • p.val = x from congrArg Subtype.val ht).symm.trans (by rw [pn,smul_zero])
  have prop : coordinateHyperplane p.val ≠ ⊤ := by
    intro e
    have d := hyper_dim _ pn
    rw [e,finrank_top,show finrank K (V K) = 4 by simp [V]] at d
    contradiction
  let avoid (b : Bool) := if b then Submodule.span K {l} else coordinateHyperplane p.val
  obtain ⟨f,hf,out⟩ := op.avoid ne avoid (by intro b;cases b;exact prop;exact proper)
  refine ⟨f,hf,out true,?_⟩
  intro x hx fx
  obtain ⟨t,ht⟩ := hp ⟨x,hx⟩
  have e : t • p.val = x := congrArg Subtype.val ht
  rw [← e,dotProduct_smul,smul_eq_mul,dotProduct_comm] at fx
  rw [← e,(mul_eq_zero.mp fx).resolve_right (show p.val ⬝ᵥ f ≠ 0 from out false),zero_smul]

theorem live_center (h : Center a η f) : ∃ p : V K, f ⬝ᵥ p = 0 ∧ Live a η p := by
  obtain ⟨fn,c,J,R,_,rd,_⟩ := h
  obtain ⟨p,e⟩ := rd.core.h1
  refine ⟨p ᵥ* J,by rw [dotProduct_comm,← dotProduct_mulVec,rd.hf,dotProduct_zero],?_⟩
  intro i z
  have one : word (a.rescale c) η J p i = 1 := congrFun e i
  change (a.toCoefficients.rescale c).alpha (vecMulVec η (p ᵥ* J)) i = 1 at one
  rw [Coefficients.alpha_rescale,LinearMap.comp_apply] at one
  change ((c i)⁻¹ : Kˣ).val * words a η (p ᵥ* J) i = 1 at one
  rw [z,mul_zero] at one
  exact zero_ne_one one

theorem Cubical.low_on_chart (B : Cubical L P U)
    (dim : finrank K L = 3) (dp : finrank K P = 3)
    (ln : l ≠ 0) (lm : sqForm l ∈ L)
    (wide : ∀ x ∈ P, x ≠ 0 → 2 ≤ finrank K (atPoint L x)) :
    finrank K (P.map U) ≤ 1 := by
  by_contra! big
  have trivialKer : P ⊓ U.ker = ⊥ := by
    apply le_bot_iff.mp
    intro x hx
    change x = 0
    by_contra xn
    have h := wide x hx.1 xn
    have q := B.cost hx
    omega
  have onto : P.map U = L := by
    have d := count_kernel U P
    rw [trivialKer,finrank_bot,add_zero,dp] at d
    exact Submodule.eq_of_le_of_finrank_le B.sub (d.trans dim.symm).ge
  obtain ⟨x,hx,ex⟩ := onto.ge lm
  have xn : x ≠ 0 := fun e => sq_nonzero ln (ex.symm.trans (by rw [e,map_zero]))
  have low : atPoint L x ≤ Submodule.span K {l} := by
    rintro _ ⟨Q,hQ,rfl⟩
    obtain ⟨y,hy,rfl⟩ := onto.ge hQ
    change U y x ∈ Submodule.span K {l}
    rw [B.swap y hy x hx,ex]
    exact Submodule.mem_span_singleton.mpr ⟨_,rfl⟩
  have two := (wide x hx xn).trans (Submodule.finrank_mono low)
  rw [finrank_span_singleton ln] at two
  contradiction

theorem Concise.free_plane (C : Concise L) (fn : f ≠ 0) (out : sqForm f ∉ L)
    (Q : Maps K) (hQ : Q ∈ L) (zero : ∀ x ∈ coordinateHyperplane f, Q x = 0) :
    Q = 0 := by
  obtain ⟨s,rfl⟩ := Submodule.mem_span_singleton.mp (sq_kill (C.sym _ hQ) fn zero)
  by_cases sn : s = 0
  · rw [sn,zero_smul]
  exact False.elim (out ((L.smul_mem_iff sn).mp hQ))

theorem Boundary.not_three [IsAlgClosed K] (A : Boundary a η S)
    (rect : RectBound K 3 33) (three : finrank K (rowSpace a η) = 3) : False := by
  obtain ⟨d,dn⟩ := A.element
  let M := (forms a η d).range
  have dim : finrank K M = 3 := (A.forms_dim dn).trans three
  have C : Concise M := A.concise rect dn
  have cap : NoTwo M := fun _ B => A.cubic_small rect dn three B
  obtain ⟨F,mF,nF⟩ := A.some_column dn three
  have full := A.column_full dn mF ⊤
  obtain ⟨l,ln,lm⟩ := full.one_square C (cap _ full) nF
  obtain ⟨f,hf,out,avoid⟩ := plane_avoids A.data.win.line A.data.win.live ln
    (C.pin_small dim ln lm cap)
  have fn := (A.data.win.center _ hf).1
  have ff := C.free_plane fn (fun h => out (sq_unique_line cap ln lm h))
  let P := coordinateHyperplane f
  have dp : finrank K P = 3 := Nat.add_right_cancel (hyper_dim _ fn)
  have wide (x : V K) (hx : x ∈ P) (xn : x ≠ 0) : 2 ≤ finrank K (atPoint M x) := by
    by_contra! low
    obtain ⟨Q,hQ,nz⟩ := C.live _ xn
    have q : Q x ∈ atPoint M x := ⟨Q,hQ,rfl⟩
    have sub : atPoint M x ≤ Submodule.span K {Q x} :=
      (lines_equal (Nat.le_of_lt_succ low) (finrank_span_singleton nz).le q
        (Submodule.subset_span (Set.mem_singleton _)) nz).le
    have raw : (Cubic.matrix a η d x).mulVecLin.range ≤ Submodule.span K {Q x} := by
      rw [← atPoint_eq];exact sub
    have hit := (A.special_square (A.three_variable rect dn three) dn xn nz three.ge raw).2
    exact xn (avoid x (mem_pin.mpr (sub.trans (Submodule.span_le.mpr
      (Set.singleton_subset_iff.mpr (sq_unique_line cap ln lm hit))))) hx)
  let U := (forms a η d).comp F
  have ok := A.column_full dn mF P
  have lo (W : Family K) (B : Cubical M P W) :=
    B.low_on_chart dim dp ln lm wide
  have pos : 1 ≤ finrank K (P.map U) := by
    apply Submodule.one_le_finrank_iff.mpr
    intro eq
    apply nF
    apply LinearMap.ext
    intro x
    apply ff _ (show U x ∈ M from ⟨_,rfl⟩)
    intro y hy
    rw [full.swap x trivial y trivial]
    have yz : U y = 0 := eq.le ⟨y,hy,rfl⟩
    rw [yz]
    rfl
  obtain ⟨p,fp,lp⟩ := live_center (A.data.win.center _ hf)
  have bound : finrank K (P ⊓ U.ker : Submodule K _) ≤ 1 := by
    apply line_limit A.data.win.prep (A.data.win.dim _ hf) le_rfl lp fp inf_le_left
      (Boundary.annih_dim three)
    intro z hz y x hx
    have B := column_partial d hz y
    have shared := ok.shared B ff pos (lo _ B) (lo _ (ok.add B))
    rw [← A.forms_ker dn]
    exact shared hx
  exact (show ∀ m n : ℕ, m ≤ 1 → n ≤ 1 → m+n=3 → False by omega)
    _ _ (lo _ ok) bound ((count_kernel U P).trans dp)

end
end Length39.Three
#print axioms Length39.Three.Boundary.not_three
