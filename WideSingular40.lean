module

public import FourWide26

@[expose] public section

/-! A commuting family containing the identity and acting faithfully
in dimensions two or three has at most the dimension of its space. -/
namespace Length39.WideFour
open Matrix Module MMRank Projection44 Rank38 Square39 Moving39 Rank344 Five39 High39
noncomputable section
variable {K U X : Type*} [Field K]
  [AddCommGroup U] [Module K U] [FiniteDimensional K U]
  [AddCommGroup X] [Module K X] [FiniteDimensional K X]


theorem commuting_small (A : U →ₗ[K] End K X) (e : U) (unit : A e = LinearMap.id)
    (dim : 2 ≤ finrank K X) (upper : finrank K X ≤ 3)
    (large : finrank K X < finrank K U)
    (faithful : ∀ u, A u = 0 → u = 0)
    (comm : ∀ u v x, A u (A v x) = A v (A u x)) : False := by
  have rich : ∃ x : X, 2 ≤ finrank K (A.flip x).range := by
    by_contra! small
    obtain ⟨L,dl,le⟩ := rank_one_image A.flip (dim.trans large.le)
      (fun x => Nat.le_of_lt_succ (small x)) (fun u all => faithful u (LinearMap.ext all))
    have top : L = ⊤ := by
      apply top_unique
      intro x _
      exact le x ⟨e,by rw [LinearMap.flip_apply,unit];rfl⟩
    rw [top,finrank_top] at dl
    omega
  obtain ⟨x,hx⟩ := rich
  let E := (A.flip x).range
  let N := (A.flip x).ker
  have size : finrank K E + finrank K N = finrank K U :=
    (A.flip x).finrank_range_add_finrank_ker
  have pos : 1 ≤ finrank K N := by have := E.finrank_le;omega
  have kill (u : U) (hu : u ∈ N) : E ≤ (A u).ker := by
    rintro _ ⟨w,rfl⟩
    rw [LinearMap.mem_ker,LinearMap.flip_apply,comm,show A u x = 0 from hu,map_zero]
  have out : ¬(⊤ : Submodule K X) ≤ E := by
    intro top
    obtain ⟨u,hu,un⟩ := N.ne_bot_iff.mp (Submodule.one_le_finrank_iff.mp pos)
    exact un (faithful _ (LinearMap.ext fun y => kill u hu (top Submodule.mem_top)))
  have strict := Submodule.finrank_lt_finrank_of_lt
    (lt_of_le_not_ge (show E ≤ ⊤ from le_top) out)
  rw [finrank_top] at strict
  change 2 ≤ finrank K E at hx
  obtain ⟨y,_,ny⟩ := Set.not_subset.mp out
  have span (z : X) (nz : z ∉ E) : E ⊔ Submodule.span K {z} = ⊤ :=
    Submodule.eq_top_of_finrank_eq (by rw [Submodule.finrank_sup_span_singleton nz];omega)
  have detect (z : X) (nz : z ∉ E) (u : U) (hu : u ∈ N) (h : A u z = 0) : u = 0 := by
    have le := sup_le (kill u hu) ((Submodule.span_singleton_le_iff_mem _ _).mpr
      (show z ∈ (A u).ker from h))
    rw [span z nz] at le
    exact faithful _ (LinearMap.ext fun w => le Submodule.mem_top)
  let B := (A.flip y).domRestrict N
  have inj : Function.Injective B :=
    (injective_iff_map_eq_zero B).mpr (fun u h => Subtype.ext (detect y ny _ u.property h))
  have db : 2 ≤ finrank K B.range := by rw [LinearMap.finrank_range_of_inj inj];omega
  have scalar (v : U) : ∃ c : K, ∀ z ∈ B.range, A v z = c • z := by
    obtain ⟨s,hs,t,ht,eq⟩ := Submodule.mem_sup.mp ((span y ny).ge
      (show A v y ∈ (⊤ : Submodule K X) from trivial))
    obtain ⟨c,rfl⟩ := Submodule.mem_span_singleton.mp ht
    refine ⟨c,?_⟩
    rintro _ ⟨u,rfl⟩
    change A v (A u.val y) = c • A u.val y
    rw [comm,← eq,map_add,LinearMap.mem_ker.mp (kill _ u.property hs),zero_add,map_smul]
  have le : B.range ≤ E := by
    intro z hz
    by_contra nz
    obtain ⟨u,hu,un⟩ := N.ne_bot_iff.mp (Submodule.one_le_finrank_iff.mp pos)
    obtain ⟨c,hc⟩ := scalar u
    by_cases cn : c = 0
    · exact un (detect z nz u hu (by rw [hc z hz,cn,zero_smul]))
    have inc : B.range ≤ (A u).range := by
      intro t ht
      exact ⟨c⁻¹ • t,by rw [map_smul,hc t ht,inv_smul_smul₀ cn]⟩
    have l := db.trans (Submodule.finrank_mono inc)
    have k := Submodule.finrank_mono (kill u hu)
    have d := (A u).finrank_range_add_finrank_ker
    omega
  have eq := Submodule.eq_of_le_of_finrank_le le (by omega)
  have mem : x ∈ E := ⟨e,by rw [LinearMap.flip_apply,unit];rfl⟩
  have line : E ≤ Submodule.span K {x} := by
    rintro _ ⟨v,rfl⟩
    obtain ⟨c,hc⟩ := scalar v
    exact Submodule.mem_span_singleton.mpr ⟨c,(hc _ (eq.ge mem)).symm⟩
  have lo := hx.trans (Submodule.finrank_mono line)
  by_cases xn : x = 0
  · rw [xn,Submodule.span_zero_singleton,finrank_bot] at lo
    contradiction
  rw [finrank_span_singleton xn] at lo
  contradiction

end
end Length39.WideFour

#print axioms Length39.WideFour.commuting_small

/-! A commuting pencil of maps with a fixed kernel plane cannot
have minimum rank two. Use the induced maps to the quotient first,
and then the maps to the kernel itself. -/
namespace Length39.WideFour
open Matrix Module MMRank Projection44 Rank38 Square39 Moving39 Rank344 Five39 High39
noncomputable section
variable {K U X : Type*} [Field K]
  [AddCommGroup U] [Module K U] [FiniteDimensional K U]
  [AddCommGroup X] [Module K X] [FiniteDimensional K X]

variable [IsAlgClosed K]
theorem zero_on_pair {Y : Type*} [AddCommGroup Y] [Module K Y] [FiniteDimensional K Y]
    (M : X →ₗ[K] U →ₗ[K] Y) (D : Submodule K X)
    (d : finrank K D = 2) (k : finrank K X = 4) (l : finrank K Y = 2)
    (many : 2 ≤ finrank K U) : ∃ u : U, u ≠ 0 ∧ ∃ x ∉ D, M x u = 0 := by
  obtain ⟨C,cc⟩ := D.exists_isCompl
  have dc := Submodule.finrank_add_eq_of_isCompl cc
  have c2 : finrank K C = 2 := by omega
  let _ : Nontrivial C := Module.nontrivial_of_finrank_pos (R:=K) (show 0 < finrank K C by omega)
  by_contra! no
  have lim := finrank_right_le_one_of_nonsingular_bilinear (c2.trans l.symm)
    (M.domRestrict C) (by
      intro x u hx
      by_cases un : u = 0
      · exact Or.inr un
      left
      have sub : x.val ∈ D := by_contra (fun e => no u un x.val e hx)
      exact Subtype.ext ((show D ⊓ C = ⊥ from cc.inf_eq_bot).le ⟨sub,x.property⟩))
  omega

theorem commuting_kernel (A : U →ₗ[K] End K X) (D : Submodule K X)
    (d : finrank K D = 2) (k : finrank K X = 4) (many : 2 ≤ finrank K U)
    (high : ∀ u, u ≠ 0 → 2 ≤ finrank K (A u).range)
    (sub : ∀ u, D ≤ (A u).ker)
    (comm : ∀ u v x, A u (A v x) = A v (A u x)) : False := by
  have exactK (u : U) (hu : u ≠ 0) : (A u).ker = D := by
    have lo := high u hu
    have eq := (A u).finrank_range_add_finrank_ker
    exact (Submodule.eq_of_le_of_finrank_le (sub u) (by omega)).symm
  have move (u : U) (hu : u ≠ 0) (x : X) (hx : A u x ∈ D) (v : U) : A v x ∈ D := by
    rw [← exactK u hu,LinearMap.mem_ker,comm]
    exact sub _ hx
  let P := (D.mkQ.compRight K).comp A.flip
  have dq : finrank K (X ⧸ D) = 2 := by rw [Submodule.finrank_quotient,d,k]
  obtain ⟨u,un,x,out,hit⟩ := zero_on_pair P D d k dq many
  let W := D.comap (A u)
  have inside : D ≤ W := by
    intro y hy
    change A u y ∈ D
    rw [LinearMap.mem_ker.mp (sub _ hy)]
    exact D.zero_mem
  have member : x ∈ W := (Submodule.Quotient.mk_eq_zero D).mp hit
  have dim := Submodule.finrank_lt_finrank_of_lt
    (lt_of_le_not_ge inside (fun h => out (h member)))
  have top : W = ⊤ := by
    by_contra bad
    have l := Submodule.finrank_lt_finrank_of_lt (lt_top_iff_ne_top.mpr bad)
    rw [finrank_top] at l
    have dw : finrank K W = 3 := by omega
    obtain ⟨y,_,ny⟩ := Set.not_subset.mp (show ¬ (⊤ : Submodule K X) ≤ W from
      fun e => bad (top_unique e))
    let Q := W.mkQ.comp (A.flip y)
    have ne : Q.ker ≠ ⊥ := LinearMap.ker_ne_bot_of_finrank_lt (by
      rw [Submodule.finrank_quotient,k,dw];omega)
    obtain ⟨v,hv,vn⟩ := Q.ker.ne_bot_iff.mp ne
    have uv : A u (A v y) ∈ D := (Submodule.Quotient.mk_eq_zero W).mp (LinearMap.mem_ker.mp hv)
    rw [comm] at uv
    have le : (A.flip y).range ≤ W := by
      rintro _ ⟨w,rfl⟩
      change A u (A w y) ∈ D
      rw [comm]
      exact move v vn _ uv w
    have inj : Function.Injective (D.mkQ.comp (A.flip y)) := by
      apply (injective_iff_map_eq_zero _).mpr
      intro w hw
      by_contra wn
      exact ny (move w wn y ((Submodule.Quotient.mk_eq_zero D).mp hw) u)
    have hi := Submodule.finrank_mono (Submodule.map_mono (f:=D.mkQ) le)
    rw [← LinearMap.range_comp,LinearMap.finrank_range_of_inj inj] at hi
    have eq := count_kernel D.mkQ W
    rw [Submodule.ker_mkQ,inf_eq_right.mpr inside] at eq
    omega
  have all (y : X) (w : U) : A w y ∈ D := move u un y (top.ge Submodule.mem_top) w
  let B : X →ₗ[K] U →ₗ[K] D :=
    { toFun := fun y => (A.flip y).codRestrict D (all y)
      map_add' := by intro y z;apply LinearMap.ext;intro w;exact Subtype.ext (map_add (A w) y z)
      map_smul' := by intro c y;apply LinearMap.ext;intro w;exact Subtype.ext (map_smul (A w) c y) }
  obtain ⟨v,vn,y,ny,h⟩ := zero_on_pair B D d k d many
  exact ny ((exactK v vn).le (LinearMap.mem_ker.mpr (congrArg Subtype.val h)))

end
end Length39.WideFour

#print axioms Length39.WideFour.commuting_kernel

/-! Commutators of a four-dimensional endomorphism space. -/
namespace Length39.WideFour
open Matrix Module MMRank Projection44 Rank38 Square39 Moving39 Rank344 Five39 High39
noncomputable section
variable {K U X : Type*} [Field K]
  [AddCommGroup U] [Module K U] [FiniteDimensional K U]
  [AddCommGroup X] [Module K X] [FiniteDimensional K X]

abbrev Ops (K : Type*) [Field K] := V K →ₗ[K] End K (V K)

def turn (A : Ops K) : V K →ₗ[K] V K →ₗ[K] End K (V K) where
  toFun u :=
    { toFun := fun v => (A u).comp (A v) - (A v).comp (A u)
      map_add' := by intro v w;rw [map_add,LinearMap.comp_add,LinearMap.add_comp];abel
      map_smul' := by intro c v;rw [map_smul,LinearMap.comp_smul,LinearMap.smul_comp,smul_sub];rfl }
  map_add' := by
    intro u v
    apply LinearMap.ext;intro w
    change (A (u+v)).comp _ - _ = ((A u).comp (A w) - (A w).comp (A u)) + ((A v).comp (A w) - (A w).comp (A v))
    simp only [map_add,LinearMap.add_comp,LinearMap.comp_add]
    abel
  map_smul' := by
    intro c u
    apply LinearMap.ext;intro v
    change (A (c • u)).comp _ - _ = c • ((A u).comp (A v) - (A v).comp (A u))
    rw [map_smul,LinearMap.smul_comp,LinearMap.comp_smul,smul_sub]

theorem turned (A : Ops K) (u v x : V K) :
    turn A u v x = A u (A v x) - A v (A u x) := rfl

theorem turn_self (A : Ops K) (u : V K) : turn A u u = 0 := sub_self _

theorem turn_swap (A : Ops K) (u v : V K) : turn A u v = -turn A v u :=
  (neg_sub _ _).symm

theorem on_generator (A : Ops K) (u v p : V K)
    (inc : (turn A u v).range ≤ Submodule.span K {p}) : turn A u v p = 0 := by
  let C := turn A u v
  have z : trace (LinearMap.toMatrix' C) = 0 := by
    change trace (LinearMap.toMatrix' ((A u).comp (A v) - (A v).comp (A u))) = 0
    rw [map_sub,LinearMap.toMatrix'_comp,LinearMap.toMatrix'_comp,trace_sub,trace_mul_comm,sub_self]
  choose s hs using fun j : Fin 4 => Submodule.mem_span_singleton.mp
    (inc (show C (Pi.single j 1) ∈ C.range from ⟨_,rfl⟩))
  have eq : LinearMap.toMatrix' C = vecMulVec p s := by
    ext i j
    rw [LinearMap.toMatrix'_apply,← hs j]
    exact mul_comm _ _
  rw [eq,trace_vecMulVec,dotProduct_comm] at z
  change C p = 0
  rw [← LinearMap.toMatrix'_mulVec C p,eq,vecMulVec_mulVec,z,op_smul_eq_smul,zero_smul]

theorem jacobi (A : Ops K) (u v w x : V K) :
    A w (turn A u v x) + A u (turn A v w x) + A v (turn A w u x) =
    turn A u v (A w x) + turn A v w (A u x) + turn A w u (A v x) := by
  simp only [turned,map_sub]
  abel

structure System (A : Ops K) (e : V K) : Prop where
  unit : A e = LinearMap.id
  high : ∀ u : V K, u ≠ 0 → 2 ≤ finrank K (A u).range

namespace System
variable {A : Ops K} {e p : V K} (B : System A e)
include B

theorem quotient (pn : p ≠ 0)
    (inc : ∀ u v, (turn A u v).range ≤ Submodule.span K {p})
    (stable : ∀ u, A u p ∈ Submodule.span K {p}) : False := by
  let D := Submodule.span K {p}
  have d : finrank K D = 1 := finrank_span_singleton pn
  have sub (u : V K) : D ≤ D.comap (A u) :=
    (Submodule.span_singleton_le_iff_mem _ _).mpr (stable u)
  let Q : V K →ₗ[K] End K (V K ⧸ D) :=
    { toFun := fun u => D.mapQ D (A u) (sub u)
      map_add' := by
        intro u v
        apply LinearMap.ext
        intro x
        obtain ⟨y,rfl⟩ := D.mkQ_surjective x
        change D.mkQ (A (u+v) y) = D.mkQ (A u y) + D.mkQ (A v y)
        rw [map_add,LinearMap.add_apply,map_add]
      map_smul' := by
        intro t u
        apply LinearMap.ext
        intro x
        obtain ⟨y,rfl⟩ := D.mkQ_surjective x
        change D.mkQ (A (t • u) y) = t • D.mkQ (A u y)
        rw [map_smul,LinearMap.smul_apply,map_smul] }
  have one : Q e = LinearMap.id := by
    apply LinearMap.ext
    intro x
    obtain ⟨y,rfl⟩ := D.mkQ_surjective x
    change D.mkQ (A e y) = D.mkQ y
    rw [B.unit];rfl
  have dim : finrank K (V K) = 4 := by simp [V]
  have small : finrank K (V K ⧸ D) = 3 := by rw [Submodule.finrank_quotient,d,dim]
  apply commuting_small Q e one (by omega) small.le (by omega)
  · intro u zero
    by_contra un
    have le : (A u).range ≤ D := by
      rintro _ ⟨x,rfl⟩
      exact (Submodule.Quotient.mk_eq_zero D).mp (DFunLike.congr_fun zero (D.mkQ x))
    have := (B.high u un).trans (Submodule.finrank_mono le)
    omega
  intro u v x
  obtain ⟨y,rfl⟩ := D.mkQ_surjective x
  change D.mkQ (A u (A v y)) = D.mkQ (A v (A u y))
  rw [← sub_eq_zero,← map_sub]
  exact (Submodule.Quotient.mk_eq_zero D).mpr (inc u v ⟨y,rfl⟩)

theorem not_commuting [IsAlgClosed K] :
    ∃ u v x : V K, turn A u v x ≠ 0 := by
  by_contra! all
  obtain ⟨q,qn,sub⟩ := Five39.common_row A (fun u v x => sub_eq_zero.mp (all u v x)) inferInstance
  exact B.quotient qn (fun u v => by rintro _ ⟨x,rfl⟩;rw [all];exact Submodule.zero_mem _)
    (fun u => sub ⟨u,rfl⟩)

end System

end
end Length39.WideFour

#print axioms Length39.WideFour.System.not_commuting

/-! The Jacobi identity bounds the orbit of a common commutator
column by three dimensions. Its annihilator commutes and kills the
entire orbit. -/
namespace Length39.WideFour
open Matrix Module MMRank Projection44 Rank38 Square39 Moving39 Rank344 Five39 High39
noncomputable section
variable {K U X : Type*} [Field K]
  [AddCommGroup U] [Module K U] [FiniteDimensional K U]
  [AddCommGroup X] [Module K X] [FiniteDimensional K X]


theorem one_or_zero (x : V K) : finrank K (Submodule.span K {x}) ≤ 1 := by
  by_cases e : x = 0
  · rw [e,Submodule.span_zero_singleton,finrank_bot];decide
  exact (finrank_span_singleton e).le

theorem orbit_bound {A : Ops K} {p : V K}
    (inc : ∀ u v, (turn A u v).range ≤ Submodule.span K {p})
    {u v x : V K} (nz : turn A u v x ≠ 0) :
    finrank K (A.flip p).range ≤ 3 := by
  let H := Submodule.span K {p}
  let M := Submodule.span K {A u p}
  let N := Submodule.span K {A v p}
  let D := (H ⊔ M) ⊔ N
  have low : finrank K D ≤ 3 := by
    have d := Submodule.finrank_sup_add_finrank_inf_eq H M
    have k := Submodule.finrank_sup_add_finrank_inf_eq (H ⊔ M) N
    have h₁ : finrank K H ≤ 1 := one_or_zero _
    have h₂ : finrank K M ≤ 1 := one_or_zero _
    have h₃ : finrank K N ≤ 1 := one_or_zero _
    unfold D
    omega
  have hd : H ≤ D := le_sup_left.trans le_sup_left
  have md : M ≤ D := le_sup_right.trans le_sup_left
  have nd : N ≤ D := le_sup_right
  have belongs (i j z : V K) : turn A i j z ∈ H := inc i j ⟨_,rfl⟩
  have sub : (A.flip p).range ≤ D := by
    rintro _ ⟨w,rfl⟩
    obtain ⟨c,e⟩ := Submodule.mem_span_singleton.mp (belongs u v x)
    have cn : c ≠ 0 := fun h => nz (by rw [← e,h,zero_smul])
    obtain ⟨s,hs⟩ := Submodule.mem_span_singleton.mp (belongs v w x)
    obtain ⟨t,ht⟩ := Submodule.mem_span_singleton.mp (belongs w u x)
    have h := hd (H.add_mem (H.add_mem (belongs u v (A w x)) (belongs v w (A u x)))
      (belongs w u (A v x)))
    rw [← jacobi,← e,← hs,← ht,map_smul,map_smul,map_smul] at h
    exact (D.smul_mem_iff cn).mp ((Submodule.add_mem_iff_left D
      (md (Submodule.mem_span_singleton.mpr ⟨s,rfl⟩))).mp
      ((Submodule.add_mem_iff_left D (nd (Submodule.mem_span_singleton.mpr ⟨t,rfl⟩))).mp h))
  exact (Submodule.finrank_mono sub).trans low

namespace System
variable {A : Ops K} {e : V K} (B : System A e)
include B

theorem no_column [IsAlgClosed K] (p : V K) (pn : p ≠ 0)
    (inc : ∀ u v, (turn A u v).range ≤ Submodule.span K {p}) : False := by
  let D := (A.flip p).range
  let H := (A.flip p).ker
  obtain ⟨u,v,x,nz⟩ := B.not_commuting
  have cap : finrank K D ≤ 3 := orbit_bound inc nz
  have dim : finrank K D + finrank K H = 4 :=
    (A.flip p).finrank_range_add_finrank_ker.trans (by simp [V])
  have kill (z : H) : D ≤ (A z.val).ker := by
    rintro _ ⟨y,rfl⟩
    have h := on_generator A z.val y p (inc _ _)
    rw [turned,show A z.val p = 0 from z.property,map_zero,sub_zero] at h
    exact h
  have non : ¬ ∀ v, A v p ∈ Submodule.span K {p} := B.quotient pn inc
  push Not at non
  obtain ⟨w,out⟩ := non
  have d : finrank K D = 2 := by
    obtain ⟨z,hz,zn⟩ := H.ne_bot_iff.mp (Submodule.one_le_finrank_iff.mp (by omega))
    have hi := Submodule.finrank_mono (kill ⟨z,hz⟩)
    change finrank K D ≤ finrank K (A z).ker at hi
    have big := B.high z zn
    have count := (A z).finrank_range_add_finrank_ker
    rw [show finrank K (V K) = 4 by simp [V]] at count
    have lo := Submodule.finrank_mono (sup_le
      ((Submodule.span_singleton_le_iff_mem _ _).mpr (show p ∈ D from
        ⟨e,by rw [LinearMap.flip_apply,B.unit];rfl⟩))
      ((Submodule.span_singleton_le_iff_mem _ _).mpr (show A w p ∈ D from ⟨w,rfl⟩)))
    rw [Submodule.finrank_sup_span_singleton out,finrank_span_singleton pn] at lo
    omega
  apply commuting_kernel (A.domRestrict H) D d (by simp [V]) (by omega)
    (fun z zn => B.high _ (fun h => zn (Subtype.ext h))) kill
  intro i j t
  have zero (v : H) (r s : V K) : A v.val (turn A r s t) = 0 := by
    obtain ⟨c,hc⟩ := Submodule.mem_span_singleton.mp (inc r s ⟨t,rfl⟩)
    rw [← hc,map_smul,show A v.val p = 0 from v.property,smul_zero]
  have small : A w (turn A i.val j.val t) ∈ Submodule.span K {p} := by
    let L := Submodule.span K {p}
    have z := L.add_mem (L.add_mem (inc i.val j.val ⟨A w t,rfl⟩)
      (inc j.val w ⟨A i.val t,rfl⟩)) (inc w i.val ⟨A j.val t,rfl⟩)
    rw [← jacobi,zero,zero,add_zero,add_zero] at z
    exact z
  obtain ⟨c,hc⟩ := Submodule.mem_span_singleton.mp (inc i.val j.val ⟨t,rfl⟩)
  by_cases cn : c = 0
  · rw [cn,zero_smul] at hc
    exact sub_eq_zero.mp hc.symm
  rw [← hc,map_smul] at small
  exact (out ((Submodule.smul_mem_iff _ cn).mp small)).elim

end System

end
end Length39.WideFour

#print axioms Length39.WideFour.System.no_column

/-! Modulo the identity the argument space has dimension three.
Consequently the sum of two commutators is a commutator. -/
namespace Length39.WideFour
open Matrix Module MMRank Projection44 Rank38 Square39 Moving39 Rank344 Five39 High39
noncomputable section
variable {K U X : Type*} [Field K]
  [AddCommGroup U] [Module K U] [FiniteDimensional K U]
  [AddCommGroup X] [Module K X] [FiniteDimensional K X]

namespace System
variable {A : Ops K} {e : V K} (B : System A e)
include B

theorem left (v : V K) : turn A e v = 0 := by
  apply LinearMap.ext
  intro x
  rw [turned,B.unit,LinearMap.id_apply,LinearMap.id_apply,sub_self]
  rfl

theorem right (v : V K) : turn A v e = 0 := by rw [turn_swap,B.left,neg_zero]

theorem unit_ne : e ≠ 0 := by
  intro h
  have z := B.unit
  rw [h,map_zero] at z
  obtain ⟨x,hx⟩ := exists_ne (0 : V K)
  exact hx (DFunLike.congr_fun z x).symm

theorem sum_turn (x y u v : V K) :
    ∃ r s : V K, turn A x y + turn A u v = turn A r s := by
  by_cases xin : x ∈ Submodule.span K {e}
  · obtain ⟨a,rfl⟩ := Submodule.mem_span_singleton.mp xin
    exact ⟨u,v,by rw [map_smul,LinearMap.smul_apply,B.left,smul_zero,zero_add]⟩
  let L := Submodule.span K {e} ⊔ Submodule.span K {x}
  by_cases yin : y ∈ L
  · obtain ⟨_,r,_,s,rfl⟩ := Submodule.mem_sup.mp yin
    obtain ⟨a,rfl⟩ := Submodule.mem_span_singleton.mp r
    obtain ⟨b,rfl⟩ := Submodule.mem_span_singleton.mp s
    exact ⟨u,v,by rw [map_add,map_smul,map_smul,B.right,turn_self,smul_zero,smul_zero,
      zero_add,zero_add]⟩
  let H := L ⊔ Submodule.span K {y}
  have write (t : V K) (ht : t ∈ H) : ∃ a b c : K, t = (a • e + b • x) + c • y := by
    obtain ⟨_,h,_,s,rfl⟩ := Submodule.mem_sup.mp ht
    obtain ⟨_,r,_,k,rfl⟩ := Submodule.mem_sup.mp h
    obtain ⟨a,rfl⟩ := Submodule.mem_span_singleton.mp r
    obtain ⟨b,rfl⟩ := Submodule.mem_span_singleton.mp k
    obtain ⟨c,rfl⟩ := Submodule.mem_span_singleton.mp s
    exact ⟨a,b,c,rfl⟩
  by_cases uin : u ∈ H
  · obtain ⟨a,b,c,rfl⟩ := write u uin
    refine ⟨x-c • v,y+b • v,?_⟩
    simp only [map_add,map_sub,map_smul,LinearMap.add_apply,LinearMap.sub_apply,
      LinearMap.smul_apply,B.left,turn_self,smul_zero,zero_add,turn_swap A v y,smul_neg]
    abel
  have top : H ⊔ Submodule.span K {u} = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    rw [Submodule.finrank_sup_span_singleton uin,
      show finrank K H = finrank K L + 1 from Submodule.finrank_sup_span_singleton yin,
      show finrank K L = finrank K (Submodule.span K {e}) + 1 from
        Submodule.finrank_sup_span_singleton xin,finrank_span_singleton B.unit_ne]
    simp [V]
  obtain ⟨t,ht,_,hs,rfl⟩ := Submodule.mem_sup.mp
    (top.ge (show v ∈ (⊤ : Submodule K (V K)) from trivial))
  obtain ⟨a,b,c,rfl⟩ := write t ht
  obtain ⟨d,rfl⟩ := Submodule.mem_span_singleton.mp hs
  refine ⟨x+c • u,y-b • u,?_⟩
  simp only [map_add,map_sub,map_smul,LinearMap.add_apply,
    LinearMap.smul_apply,B.right,turn_self,smul_zero,zero_add,add_zero,turn_swap A x u,smul_neg]
  abel

end System

end
end Length39.WideFour

#print axioms Length39.WideFour.System.sum_turn

/-! An endomorphism space of minimum rank two containing the identity
in dimension four has a commutator of rank at least two. -/
namespace Length39.WideFour
open Matrix Module MMRank Projection44 Rank38 Square39 Moving39 Rank344 Five39 High39
noncomputable section
variable {K U X : Type*} [Field K]
  [AddCommGroup U] [Module K U] [FiniteDimensional K U]
  [AddCommGroup X] [Module K X] [FiniteDimensional K X]


theorem kernel_of_sum (M N : End K X) (low : finrank K (M + N).range ≤ 1)
    (apart : ¬ M.range ≤ N.range) : M.ker ≤ N.ker := by
  intro x hx
  by_contra bad
  have hn : N x ≠ 0 := bad
  have eq : (M+N) x = N x := by rw [LinearMap.add_apply,LinearMap.mem_ker.mp hx,zero_add]
  have sub : Submodule.span K {N x} ≤ N.range := (Submodule.span_singleton_le_iff_mem _ _).mpr ⟨x,rfl⟩
  have e := Submodule.eq_of_le_of_finrank_le
    ((Submodule.span_singleton_le_iff_mem _ _).mpr (show N x ∈ (M+N).range from ⟨x,eq⟩))
    (low.trans_eq (finrank_span_singleton hn).symm)
  apply apart
  rintro _ ⟨y,rfl⟩
  have h : M y + N y ∈ N.range := sub (e.ge ⟨y,rfl⟩)
  exact (Submodule.add_mem_iff_left _ (show N y ∈ N.range from ⟨y,rfl⟩)).mp h

def mirror (F : End K (V K)) : End K (V K) :=
  (LinearMap.toMatrix' F).transpose.toLin'

theorem mirror_dim (F : End K (V K)) : finrank K (mirror F).range = finrank K F.range := by
  have eq (M : M4 K) : M.toLin' = M.mulVecLin := by apply LinearMap.ext;intro x;rfl
  rw [mirror,eq]
  change (LinearMap.toMatrix' F).transpose.rank = _
  rw [Matrix.rank_transpose]
  change finrank K (LinearMap.toMatrix' F).mulVecLin.range = _
  rw [← eq,Matrix.toLin'_toMatrix']

def opposite (A : Ops K) : Ops K where
  toFun u := mirror (A u)
  map_add' := by intros;unfold mirror;rw [map_add,map_add,transpose_add,map_add]
  map_smul' := by intros;unfold mirror;rw [map_smul,map_smul,transpose_smul,map_smul];rfl

theorem opposite_turn (A : Ops K) (u v : V K) :
    turn (opposite A) u v = mirror (turn A v u) := by
  change (mirror (A u)).comp (mirror (A v)) - (mirror (A v)).comp (mirror (A u)) =
    mirror ((A v).comp (A u) - (A u).comp (A v))
  unfold mirror
  rw [map_sub,LinearMap.toMatrix'_comp,LinearMap.toMatrix'_comp,transpose_sub,
    transpose_mul,transpose_mul,map_sub,Matrix.toLin'_mul,Matrix.toLin'_mul]

namespace System
variable {A : Ops K} {e : V K} (B : System A e)
include B

theorem opposite_ok : System (opposite A) e := by
  constructor
  · change (LinearMap.toMatrix' (A e)).transpose.toLin' = _
    rw [B.unit,LinearMap.toMatrix'_id,transpose_one,Matrix.toLin'_one]
  intro u un
  exact (B.high u un).trans_eq (mirror_dim (A u)).symm

theorem clash [IsAlgClosed K] (small : ∀ u v, finrank K (turn A u v).range ≤ 1) : False := by
  obtain ⟨u,v,x,nz⟩ := B.not_commuting
  let M := turn A u v
  have line := Submodule.eq_of_le_of_finrank_le
    ((Submodule.span_singleton_le_iff_mem _ _).mpr (show M x ∈ M.range from ⟨x,rfl⟩))
    ((small u v).trans_eq (finrank_span_singleton nz).symm)
  have apart : ¬∀ i j, (turn A i j).range ≤ M.range :=
    fun h => B.no_column _ nz (fun i j => (h i j).trans line.ge)
  push Not at apart
  obtain ⟨s,t,out⟩ := apart
  let N := turn A s t
  have bn : ¬ M.range ≤ N.range := by
    intro le
    exact out (Submodule.eq_of_le_of_finrank_le le
      ((small s t).trans_eq ((finrank_span_singleton nz).symm.trans (congrArg (fun L : Submodule K (V K) =>
        finrank K L) line)))).ge
  have add (a b c d) : finrank K (turn A a b + turn A c d).range ≤ 1 := by
    obtain ⟨r,q,h⟩ := B.sum_turn a b c d
    rw [h]
    exact small _ _
  have common (i j : V K) : M.ker ≤ (turn A i j).ker := by
    by_cases h : M.range ≤ (turn A i j).range
    · have eq := Submodule.eq_of_le_of_finrank_le h
        ((small i j).trans_eq ((finrank_span_singleton nz).symm.trans (congrArg
          (fun L : Submodule K (V K) => finrank K L) line)))
      exact (kernel_of_sum M N (add _ _ _ _) bn).trans
        (kernel_of_sum N _ (add _ _ _ _) (fun h => out (h.trans eq.ge)))
    exact kernel_of_sum M _ (add _ _ _ _) h
  let L := coordinateOrthogonal M.ker
  have dim : finrank K L = 1 := by
    have d := M.finrank_range_add_finrank_ker
    have l : finrank K M.range = 1 := by rw [← line,finrank_span_singleton nz]
    rw [show finrank K (V K) = 4 by simp [V]] at d
    unfold L
    rw [finrank_coordinateOrthogonal,Fintype.card_fin]
    rw [l] at d
    exact (show ∀ k : ℕ, 1+k = 4 → 4-k = 1 by omega) _ d
  obtain ⟨p,hp,pn⟩ := L.ne_bot_iff.mp (Submodule.one_le_finrank_iff.mp dim.ge)
  have eq := Submodule.eq_of_le_of_finrank_le ((Submodule.span_singleton_le_iff_mem _ _).mpr hp)
    (dim.le.trans_eq (finrank_span_singleton pn).symm)
  apply B.opposite_ok.no_column p pn
  intro i j
  rw [opposite_turn]
  rintro _ ⟨y,rfl⟩
  apply eq.ge
  intro z hz
  change z ⬝ᵥ ((LinearMap.toMatrix' (turn A j i)).transpose *ᵥ y) = 0
  rw [dotProduct_mulVec,vecMul_transpose,LinearMap.toMatrix'_mulVec,
    LinearMap.mem_ker.mp (common _ _ hz),zero_dotProduct]

end System

end
end Length39.WideFour

#print axioms Length39.WideFour.System.clash

/-! Normalize the full response at an injective evaluation. Every
first matrix then intertwines the normalized operators on its chart. -/
namespace Length39.WideFour
open Matrix Module MMRank Projection44 Rank38 Square39 Moving39 Rank344 Five39 High39
open High39.Last High39.Growth High39.Planes High39.Tests Length39.Projected Length39.Joint SixRow
noncomputable section
open scoped Classical
variable {K I : Type*} [Field K] [Fintype I]
variable {a : Square K I} {η : V K} {S : Set (V K)} {n : ℕ}
variable {f g r s b : V K}


variable {e : V K} {J : Chart K} {R : Test K} {c : I → Kˣ} {A : Ops K}

def Identified (a : Square K I) (η e : V K) (A : Ops K) : Prop :=
  Function.Injective (response a η e) ∧
    ∀ v x : V K, response a η e (A v x) = response a η v x

theorem identify (B : Box a η S) (inj : Function.Injective (response a η e)) :
    ∃ A : Ops K, System A e ∧ Identified a η e A := by
  let _ : AddCommGroup (planeValues a η) :=
    Submodule.addCommGroup (R:=K) (M:=FullOutput a η) _
  let E := normalizedRead a η e
  have ei : Function.Injective E := fun x y h => inj (congrArg Subtype.val h)
  have onto : Function.Surjective E := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    ((show finrank K (V K) = 4 by simp [V]).trans B.dim.symm)).mp ei
  let A := (E.leftInverse.compRight K).comp (normalizedRead a η)
  have val (v x) : E (A v x) = normalizedRead a η v x := by
    change E (E.leftInverse (normalizedRead a η v x)) = normalizedRead a η v x
    obtain ⟨y,hy⟩ := onto (normalizedRead a η v x)
    rw [← hy,LinearMap.leftInverse_apply_of_inj (LinearMap.ker_eq_bot.mpr ei)]
  have eq (v x) : response a η e (A v x) = response a η v x := congrArg Subtype.val (val v x)
  refine ⟨A,⟨?_,?_⟩,inj,eq⟩
  · exact LinearMap.ext (fun x => inj (eq e x))
  intro v vn
  have same : (A v).ker = (response a η v).ker := by
    ext x
    rw [LinearMap.mem_ker,LinearMap.mem_ker,← eq,← (response a η e).map_zero,inj.eq_iff]
  have lo := response_two B.data.win.prep B.full.ge v vn
  have hi := (A v).finrank_range_add_finrank_ker
  rw [same] at hi
  have := (response a η v).finrank_range_add_finrank_ker
  omega

theorem exchange (a : Square K I) (η : V K) (J : Chart K)
    (d : D3 a η J) (z : Z3 a η J) (u v : P3 K) :
    first a η J d u * second a η J z v = first a η J d v * second a η J z u := by
  rw [a.rotate.exact_formula,a.rotate.exact_formula]
  apply Finset.sum_congr rfl
  intro i _
  change (a.toCoefficients.beta (second a η J z v) i *
    a.toCoefficients.gamma (first a η J d u) i) • a.U i =
    (a.toCoefficients.beta (second a η J z u) i *
    a.toCoefficients.gamma (first a η J d v) i) • a.U i
  rw [gamma_first,gamma_first,beta_second,beta_second]
  simp only [Pi.mul_apply]
  congr 1
  ring

namespace Identified
variable (H : Identified a η e A) {p : P3 K} (base : p ᵥ* J = e)
include H

theorem symmetry (d : D3 (a.rescale c) η J) (x : V K) (u v : P3 K) :
    A (u ᵥ* J) (x ᵥ* first (a.rescale c) η J d v) =
      A (v ᵥ* J) (x ᵥ* first (a.rescale c) η J d u) := by
  apply H.1
  rw [H.2,H.2]
  apply LinearMap.ext
  intro z
  change (x ᵥ* first (a.rescale c) η J d v) ᵥ* realize a η z (u ᵥ* J) =
    (x ᵥ* first (a.rescale c) η J d u) ᵥ* realize a η z (v ᵥ* J)
  rw [← compare_realize a η c J z u,← compare_realize a η c J z v,
    vecMul_vecMul,vecMul_vecMul,exchange]

include base

theorem represent (d : D3 (a.rescale c) η J) (x : V K) (u : P3 K) :
    A (u ᵥ* J) (x ᵥ* first (a.rescale c) η J d p) =
      x ᵥ* first (a.rescale c) η J d u := by
  rw [H.symmetry d x u p,base]
  exact H.1 (H.2 _ _)

theorem commutes (d : D3 (a.rescale c) η J) (x : V K) (u v : P3 K) :
    x ᵥ* first (a.rescale c) η J d p ∈ (turn A (u ᵥ* J) (v ᵥ* J)).ker := by
  rw [LinearMap.mem_ker,turned,H.represent base,H.represent base,H.symmetry d x u v,sub_self]

end Identified

end
end Length39.WideFour

#print axioms Length39.WideFour.Identified.commutes

/-! Reading a first word twice at the base is faithful. Another
direction cannot annihilate every first word, by the support bound. -/
namespace Length39.WideFour
open Matrix Module MMRank Projection44 Rank38 Square39 Moving39 Rank344 Five39 High39
open High39.Last High39.Growth High39.Planes High39.Tests Length39.Projected Length39.Joint SixRow
noncomputable section
open scoped Classical
variable {K I : Type*} [Field K] [Fintype I]
variable {a : Square K I} {η : V K} {S : Set (V K)} {n : ℕ}
variable {f g r s b : V K}


variable {e : V K} {J : Chart K} {R : Test K} {c : I → Kˣ} {A : Ops K} {p : P3 K}

abbrev twice (a : Square K I) (η : V K) (J : Chart K) (p : P3 K) :=
  (pencil a η J).flip p |>.flip p

theorem pencil_eq (a : Square K I) (η : V K) (J : Chart K) (d : D3 a η J) (u v : P3 K) :
    pencil a η J d u v = (v ᵥ* J) ᵥ* first a η J d u := by
  change rowLinearEquiv (J * first a η J d u) v = _
  rw [rowLinearEquiv_apply,vecMulLinear_apply,vecMul_vecMul]

theorem twice_eq (a : Square K I) (η : V K) (J : Chart K) (p : P3 K) (d : D3 a η J) :
    twice a η J p d = (p ᵥ* J) ᵥ* first a η J d p := pencil_eq _ _ _ _ _ _

namespace Identified
variable (H : Identified a η e A) (base : p ᵥ* J = e)
include H base

theorem acts (hn : η ≠ 0) (d : D3 (a.rescale c) η J) (u : P3 K) :
    A (u ᵥ* J) (twice (a.rescale c) η J p d) =
      (u ᵥ* J) ᵥ* first (a.rescale c) η J d p := by
  rw [twice_eq,H.represent base,reciprocity _ _ _ hn]

theorem faithful [Infinite K] (rect : RectBound K 3 33)
    (rd : Ready (a.rescale c) η J R f) (hr : Fintype.card I = 39)
    (small : finrank K (Z3 (a.rescale c) η J) ≤ 4) :
    Function.Injective (twice (a.rescale c) η J p) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro d hd
  apply Small.pencil_faithful rect rd hr small
  rw [map_zero]
  apply LinearMap.ext
  intro u
  apply LinearMap.ext
  intro v
  rw [pencil_eq,← H.represent base d _ u,← H.acts base rd.core.hη d v,hd,map_zero,map_zero]
  rfl
end Identified

theorem detects [Infinite K] (B : Box a η S) (hf : f ∈ S)
    (rd : Ready (a.rescale c) η J R f) (big : 2 ≤ finrank K (D3 (a.rescale c) η J))
    (u : P3 K) (zero : ∀ d : D3 (a.rescale c) η J, ∀ x : V K,
      x ᵥ* first (a.rescale c) η J d u = 0) : u = 0 := by
  by_contra un
  have fv : f ⬝ᵥ (u ᵥ* J) = 0 := by rw [dotProduct_comm,← dotProduct_mulVec,rd.hf,dotProduct_zero]
  have vn : u ᵥ* J ≠ 0 := fun e => un (rows_inj _ _ rd.core.hR (e.trans J.vecMulLinear.map_zero.symm))
  have small := Four.row_supported_one B.rect B.data hf ⟨u ᵥ* J,fv⟩
    (fun h => vn (congrArg Subtype.val h))
  let G := {i | words a η (u ᵥ* J) i = 0}
  let N := a.toCoefficients.supportedTests G
  have sub : D3 (a.rescale c) η J ≤ N.map (a.rescale c).toCoefficients.gamma := by
    intro d hd
    obtain ⟨C,hC⟩ := conductor_le_of_one_mem _ _ rd.core.h1 hd
    have val : coordinateScale c (a.toCoefficients.gamma C) = d := by
      rw [← hC]
      exact (DFunLike.congr_fun (a.toCoefficients.gamma_rescale c) C).symm
    refine ⟨C,?_,hC⟩
    apply (Coefficients.mem_supportedTests _ _ _).mpr
    intro i hi
    have eq : first (a.rescale c) η J ⟨d,hd⟩ u = 0 := by
      apply rowLinearEquiv.injective
      rw [rowLinearEquiv_apply,map_zero]
      apply LinearMap.ext
      intro x
      rw [vecMulLinear_apply,LinearMap.zero_apply]
      exact zero ⟨d,hd⟩ x
    have kill := gamma_first (a.rescale c) η J ⟨d,hd⟩ u
    rw [eq,map_zero] at kill
    change 0 = words (a.rescale c) η (u ᵥ* J) * d at kill
    rw [← val,rescale_product] at kill
    exact (mul_eq_zero.mp (congrFun kill.symm i)).resolve_left hi
  have cap := (Submodule.finrank_mono sub).trans (Submodule.finrank_map_le _ _)
  exact (by decide : ¬ (2:ℕ) ≤ 1) ((big.trans cap).trans small)

end
end Length39.WideFour

#print axioms Length39.WideFour.Identified.faithful
#print axioms Length39.WideFour.detects

/-! A commutator on an incident chart has rank at most one.
Otherwise its kernel is a plane filled by the twice-read first words.
All three chart directions act faithfully and commute on that plane. -/
namespace Length39.WideFour
open Matrix Module MMRank Projection44 Rank38 Square39 Moving39 Rank344 Five39 High39
open High39.Last High39.Growth High39.Planes High39.Tests Length39.Projected Length39.Joint SixRow
noncomputable section
open scoped Classical
variable {K I : Type*} [Field K] [Fintype I]
variable {a : Square K I} {η : V K} {S : Set (V K)} {n : ℕ}
variable {f g r s b : V K}


variable {e : V K} {J : Chart K} {R : Test K} {c : I → Kˣ} {A : Ops K} {p : P3 K}

def cut {M : P3 K →ₗ[K] End K (V K)} (N : Submodule K (V K)) (le : ∀ u, N ≤ N.comap (M u)) :
    P3 K →ₗ[K] End K N where
  toFun u := (M u).restrict (le u)
  map_add' := by
    intro u v
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    exact DFunLike.congr_fun (map_add M u v) x.val
  map_smul' := by
    intro t u
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    exact DFunLike.congr_fun (map_smul M t u) x.val

namespace Identified
variable [IsAlgClosed K] (H : Identified a η e A)
include H

theorem on_chart (B : Box a η S) (hf : f ∈ S) (he : f ⬝ᵥ e = 0)
    {v w : V K} (hv : f ⬝ᵥ v = 0) (hw : f ⬝ᵥ w = 0) :
    finrank K (turn A v w).range ≤ 1 := by
  by_contra! large
  obtain ⟨fn,c,J,R,_,rd,_⟩ := B.data.win.center _ hf
  have image := chart_image f fn J R rd.core.hR rd.hf
  obtain ⟨p,hp⟩ := image.ge (show e ∈ coordinateHyperplane f from he)
  obtain ⟨u,rfl⟩ := image.ge (show v ∈ coordinateHyperplane f from hv)
  obtain ⟨t,rfl⟩ := image.ge (show w ∈ coordinateHyperplane f from hw)
  let b := a.rescale c
  have dim : finrank K (Z3 b η J) = 4 :=
    (projected_dimension _ _ _ _ _ _ rd fn).trans (B.data.win.dim _ hf)
  have big : 2 ≤ finrank K (D3 b η J) := by
    have h := (Projection44.budget b η J rd.core.hη (rows_inj _ _ rd.core.hR)
      rd.core.h1 rd.core.hnz).1
    rw [dim,B.data.size] at h
    omega
  let P := twice b η J p
  let T := turn A (u ᵥ* J) (t ᵥ* J)
  let N := T.ker
  have inside (d : D3 b η J) (x : V K) : x ᵥ* first b η J d p ∈ N := H.commutes hp d x u t
  have sub : P.range ≤ N := by
    rintro _ ⟨d,rfl⟩
    rw [show P = twice b η J p from rfl,twice_eq]
    exact inside d _
  have low : 2 ≤ finrank K P.range :=
    big.trans_eq (LinearMap.finrank_range_of_inj
      (H.faithful hp B.rect rd B.data.size dim.le)).symm
  have cap : finrank K N ≤ 2 := by
    have d := T.finrank_range_add_finrank_ker
    rw [show finrank K (V K) = 4 by simp [V]] at d
    exact (show ∀ r s : ℕ, 1 < r → r+s = 4 → s ≤ 2 by omega) _ _ large d
  have equals := Submodule.eq_of_le_of_finrank_le sub (cap.trans low)
  have step (x : P3 K) : N ≤ N.comap (A (x ᵥ* J)) := by
    intro y hy
    obtain ⟨d,rfl⟩ := equals.ge hy
    change A (x ᵥ* J) (twice b η J p d) ∈ N
    rw [H.acts hp rd.core.hη]
    exact inside _ _
  let L := cut (M:=A.comp J.vecMulLinear) N step
  have one : L p = LinearMap.id := by
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    change A (p ᵥ* J) x.val = x.val
    rw [show p ᵥ* J = e from hp]
    exact H.1 (H.2 _ _)
  apply commuting_small L p one (low.trans (Submodule.finrank_mono sub))
    (cap.trans (by decide)) (by rw [show finrank K (P3 K) = 3 by simp [P3]];omega)
  · intro x hx
    apply detects B hf rd big
    intro d y
    have z := congrArg Subtype.val (DFunLike.congr_fun hx ⟨_,inside d y⟩)
    change A (x ᵥ* J) (y ᵥ* first b η J d p) = 0 at z
    rwa [H.represent hp] at z
  intro x y z
  apply Subtype.ext
  change A (x ᵥ* J) (A (y ᵥ* J) z.val) = A (y ᵥ* J) (A (x ᵥ* J) z.val)
  obtain ⟨d,hd⟩ := equals.ge z.property
  rw [← hd,show P = twice b η J p from rfl,twice_eq]
  exact sub_eq_zero.mp (LinearMap.mem_ker.mp (H.commutes hp d _ x y))

end Identified

end
end Length39.WideFour

#print axioms Length39.WideFour.Identified.on_chart

/-! Perturb a chart along a line of normals while fixing two
directions. The commutator bound then holds on the full space,
which rules out any injective full evaluation. -/
namespace Length39.WideFour
open Matrix Module MMRank Projection44 Rank38 Square39 Moving39 Rank344 Five39 High39
open High39.Last High39.Growth High39.Planes High39.Tests Length39.Projected Length39.Joint SixRow
noncomputable section
open scoped Classical
variable {K I : Type*} [Field K] [Fintype I]
variable {a : Square K I} {η : V K} {S : Set (V K)} {n : ℕ}
variable {f g r s b : V K}


variable {e : V K} {A : Ops K}

theorem tilt (f x y v : V K) :
    ∃ h w : V K, h ⬝ᵥ x = 0 ∧ h ⬝ᵥ y = 0 ∧ h ⬝ᵥ v = 0 ∧
      ∀ t : K, (f+t • h) ⬝ᵥ (w-t • v) = 0 := by
  let H := pairSpace x y ⊔ Submodule.span K {v}
  have cap : finrank K H ≤ 3 := by
    have d := Submodule.finrank_sup_add_finrank_inf_eq (Submodule.span K {x}) (Submodule.span K {y})
    have k := Submodule.finrank_sup_add_finrank_inf_eq (pairSpace x y) (Submodule.span K {v})
    have := one_or_zero x
    have := one_or_zero y
    have := one_or_zero v
    unfold H
    unfold pairSpace at *
    omega
  have out : ¬ (⊤ : Submodule K (V K)) ≤ H := by
    intro sub
    rw [top_unique sub,finrank_top,show finrank K (V K) = 4 by simp [V]] at cap
    contradiction
  obtain ⟨z,_,zo⟩ := Set.not_subset.mp out
  obtain ⟨h,nz,van⟩ := separate_row H z zo
  let k := (z ⬝ᵥ h)⁻¹ • h
  have kill (u : V K) (hu : u ∈ H) : k ⬝ᵥ u = 0 := by
    rw [dotProduct_comm,show k = _ • h from rfl,dotProduct_smul,van _ hu,smul_zero]
  have kv : k ⬝ᵥ v = 0 := kill _ (Submodule.mem_sup_right (Submodule.mem_span_singleton_self _))
  have kz : k ⬝ᵥ z = 1 := by
    unfold k
    rw [smul_dotProduct,dotProduct_comm h z,smul_eq_mul,inv_mul_cancel₀ nz]
  let w := (f ⬝ᵥ v) • z - (f ⬝ᵥ z) • v
  refine ⟨k,w,kill _ (Submodule.mem_sup_left (Submodule.mem_sup_left
    (Submodule.mem_span_singleton_self _))),kill _ (Submodule.mem_sup_left (Submodule.mem_sup_right
    (Submodule.mem_span_singleton_self _))),kv,?_⟩
  intro t
  unfold w
  simp only [add_dotProduct,smul_dotProduct,dotProduct_sub,dotProduct_smul,kz,kv,smul_eq_mul]
  ring

namespace Box
variable [IsAlgClosed K] (B : Box a η S)
include B

theorem turn_low (H : Identified a η e A) (hf : f ∈ S) (fe : f ⬝ᵥ e = 0)
    {x : V K} (fx : f ⬝ᵥ x = 0) (v : V K) : finrank K (turn A x v).range ≤ 1 := by
  obtain ⟨h,w,he,hx,_,all⟩ := tilt f e x v
  obtain ⟨t,out⟩ := ((B.data.win.line f hf h).union
    (finite_drop (turn A x v) (turn A x w))).exists_notMem
  have good : f+t • h ∈ S := by_contra (fun e => out (Or.inl e))
  have high : finrank K (turn A x v).range ≤ finrank K (turn A x w - t • turn A x v).range :=
    le_of_not_gt (fun lt => out (Or.inr lt))
  rw [← map_smul,← map_sub] at high
  exact high.trans (H.on_chart B good
    (by rw [add_dotProduct,smul_dotProduct,fe,he,smul_zero,add_zero])
    (by rw [add_dotProduct,smul_dotProduct,fx,hx,smul_zero,add_zero]) (all t))

theorem singular (v : V K) : ¬ Function.Injective (response a η v) := by
  intro inj
  obtain ⟨f,hf⟩ := B.data.win.live
  obtain ⟨h,w,_,_,_,all⟩ := tilt f 0 0 v
  obtain ⟨t,out⟩ := ((B.data.win.line f hf h).union
    (finite_drop (response a η v) (response a η w))).exists_notMem
  let g := f+t • h
  let e := w-t • v
  have good : g ∈ S := by_contra (fun e => out (Or.inl e))
  have ge : g ⬝ᵥ e = 0 := all t
  have hi : finrank K (response a η v).range ≤
      finrank K (response a η w - t • response a η v).range :=
    le_of_not_gt (fun lt => out (Or.inr lt))
  rw [← map_smul,← map_sub (response a η) w (t • v),LinearMap.finrank_range_of_inj inj] at hi
  have inj' : Function.Injective (response a η e) := by
    apply LinearMap.ker_eq_bot.mp
    apply Submodule.finrank_eq_zero.mp
    have d := (response a η e).finrank_range_add_finrank_ker
    change finrank K (V K) ≤ finrank K (response a η e).range at hi
    omega
  obtain ⟨A,D,H⟩ := identify B inj'
  apply D.clash
  intro x y
  by_cases gx : g ⬝ᵥ x = 0
  · exact B.turn_low H good ge gx y
  let c := (g ⬝ᵥ y) / (g ⬝ᵥ x)
  have gy : g ⬝ᵥ (y-c • x) = 0 := by
    rw [dotProduct_sub,dotProduct_smul,smul_eq_mul,show c * _ = _ from div_mul_cancel₀ _ gx,sub_self]
  have le := B.turn_low H good ge gy (-x)
  rw [map_sub,map_smul,LinearMap.sub_apply,LinearMap.smul_apply,map_neg,map_neg,turn_self,
    neg_zero,smul_zero,sub_zero,turn_swap A y x,neg_neg] at le
  exact le
end Box

end
end Length39.WideFour

#print axioms Length39.WideFour.Box.singular
