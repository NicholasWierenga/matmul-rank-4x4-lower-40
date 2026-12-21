module

public import SecondAll40
public import ZeroClasses40

@[expose] public section

/-! Scalar components of total alternation. A nonzero component
allows two different choices of the first argument modulo its kernel. -/
namespace Length39.Alt
open Matrix Module MMRank Projection44 Rank38 Square39 Moving39 Rank344 Five39 High39
open High39.Last High39.Growth High39.Planes Length39.Second
noncomputable section
variable {K I : Type*} [Field K] [Fintype I]
variable {a : Square K I} {η : V K} {S : Set (V K)} {n : ℕ}


abbrev Triples (K : Type*) := V K → V K → V K → K

def tri (m z : V K) : V K →ₗ[K] Triples K where
  toFun q u v w :=
    (q ⬝ᵥ u)*((m ⬝ᵥ v)*(z ⬝ᵥ w)-(m ⬝ᵥ w)*(z ⬝ᵥ v)) +
    (q ⬝ᵥ v)*((m ⬝ᵥ w)*(z ⬝ᵥ u)-(m ⬝ᵥ u)*(z ⬝ᵥ w)) +
    (q ⬝ᵥ w)*((m ⬝ᵥ u)*(z ⬝ᵥ v)-(m ⬝ᵥ v)*(z ⬝ᵥ u))
  map_add' := by
    intro q r
    funext u v w
    simp only [add_dotProduct,Pi.add_apply]
    ring
  map_smul' := by
    intro k q
    funext u v w
    simp only [smul_dotProduct,Pi.smul_apply,smul_eq_mul,RingHom.id_apply]
    ring

variable {q m z p : V K}

theorem value (q m z u v w : V K) :
    tri m z q u v w =
      (q ⬝ᵥ u)*((m ⬝ᵥ v)*(z ⬝ᵥ w)-(m ⬝ᵥ w)*(z ⬝ᵥ v)) +
      (q ⬝ᵥ v)*((m ⬝ᵥ w)*(z ⬝ᵥ u)-(m ⬝ᵥ u)*(z ⬝ᵥ w)) +
      (q ⬝ᵥ w)*((m ⬝ᵥ u)*(z ⬝ᵥ v)-(m ⬝ᵥ v)*(z ⬝ᵥ u)) := rfl

theorem in_ker (m z : V K) : pairSpace m z ≤ (tri m z).ker := by
  apply sup_le
  · apply (Submodule.span_singleton_le_iff_mem _ _).mpr
    apply LinearMap.mem_ker.mpr
    funext u v w
    rw [value]
    change _ = (0 : K)
    ring
  apply (Submodule.span_singleton_le_iff_mem _ _).mpr
  apply LinearMap.mem_ker.mpr
  funext u v w
  rw [value]
  change _ = (0 : K)
  ring

theorem kernel (mn : m ≠ 0) (out : z ∉ Submodule.span K {m}) :
    (tri m z).ker = pairSpace m z := by
  refine le_antisymm ?_ (in_ker m z)
  intro q hq
  by_contra bad
  obtain ⟨u,qu,zero⟩ := separate_row _ _ bad
  have mu := zero m (Submodule.mem_sup_left (Submodule.mem_span_singleton_self _))
  have zu := zero z (Submodule.mem_sup_right (Submodule.mem_span_singleton_self _))
  obtain ⟨w,zw,van⟩ := separate_row _ _ out
  have mw := van m (Submodule.mem_span_singleton_self _)
  obtain ⟨v,mv⟩ := exists_dotProduct_eq_one _ mn
  have vm : m ⬝ᵥ v = 1 := (dotProduct_comm _ _).trans mv
  have eq : tri m z q u v w = 0 :=
    congrFun (congrFun (congrFun (LinearMap.mem_ker.mp hq) u) v) w
  simp [value,mu,zu,mw,vm,qu,zw] at eq

theorem rank_two (mn : m ≠ 0) (out : z ∉ Submodule.span K {m}) :
    finrank K (tri m z).range = 2 := by
  have d := (tri m z).finrank_range_add_finrank_ker
  rw [kernel mn out,pairSpace,Submodule.finrank_sup_span_singleton out,
    finrank_span_singleton mn,show finrank K (V K) = 4 by simp [V]] at d
  omega

theorem clear (pn : p ≠ 0) (out : m ∉ Submodule.span K {p})
    (all : ∀ q u v w : V K, p ⬝ᵥ u = 0 → p ⬝ᵥ v = 0 → p ⬝ᵥ w = 0 → tri m z q u v w = 0) :
    z ∈ pairSpace p m := by
  by_contra bad
  let L := pairSpace p m ⊔ Submodule.span K {z}
  have dim : finrank K L = 3 := by
    unfold L
    rw [Submodule.finrank_sup_span_singleton bad,pairSpace,
      Submodule.finrank_sup_span_singleton out,finrank_span_singleton pn]
  have nt : ¬ (⊤ : Submodule K (V K)) ≤ L := by
    intro h
    rw [top_unique h,finrank_top,show finrank K (V K) = 4 by simp [V]] at dim
    contradiction
  obtain ⟨q,_,qn⟩ := Set.not_subset.mp nt
  obtain ⟨w,qw,zero⟩ := separate_row _ _ qn
  have pw := zero p (Submodule.mem_sup_left
    (Submodule.mem_sup_left (Submodule.mem_span_singleton_self _)))
  have mw := zero m (Submodule.mem_sup_left
    (Submodule.mem_sup_right (Submodule.mem_span_singleton_self _)))
  have zw := zero z (Submodule.mem_sup_right (Submodule.mem_span_singleton_self _))
  obtain ⟨u,mu,van⟩ := separate_row _ _ out
  have pu := van p (Submodule.mem_span_singleton_self _)
  obtain ⟨v,zv,base⟩ := separate_row _ _ bad
  have pv := base p (Submodule.mem_sup_left (Submodule.mem_span_singleton_self _))
  have mv := base m (Submodule.mem_sup_right (Submodule.mem_span_singleton_self _))
  have eq := all q u v w pu pv pw
  simp [value,mw,zw,mv,qw,mu,zv] at eq

theorem plane_of_le {z' : V K} (pn : p ≠ 0) (out : m ∉ Submodule.span K {p})
    (le : (tri m z).range ≤ (tri p z').range) : z ∈ pairSpace p m := by
  apply clear pn out
  intro q u v w pu pv pw
  obtain ⟨t,e⟩ := le (show tri m z q ∈ (tri m z).range from ⟨_,rfl⟩)
  rw [← e]
  simp [value,pu,pv,pw]

end
end Length39.Alt

#print axioms Length39.Alt.plane_of_le

/-! A scalar observation has rank two whenever it is nonzero.
In a space of dimension at most three, two active families must
therefore vanish at exactly the same observations. -/
namespace Length39.Alt
open Matrix Module MMRank Projection44 Rank38 Square39 Moving39 Rank344 Five39 High39
open High39.Last High39.Growth High39.Planes Length39.Second
noncomputable section
variable {K I : Type*} [Field K] [Fintype I]
variable {a : Square K I} {η : V K} {S : Set (V K)} {n : ℕ}


variable {X : Type*} {m p z q : V K} {r s : X → V K}

def bundle (m : V K) (r : X → V K) : V K →ₗ[K] (X → Triples K) :=
  LinearMap.pi fun h => tri m (r h)

theorem project (m : V K) (r : X → V K) (h : X) :
    (bundle m r).range.map (LinearMap.proj h) = (tri m (r h)).range := by
  rw [← LinearMap.range_comp]
  rfl

theorem shift (mn : m ≠ 0) (out : q ∉ Submodule.span K {m}) (hz : tri m z q = 0) :
    z ∈ pairSpace m q := by
  rw [← kernel mn out,LinearMap.mem_ker]
  funext u v w
  have eq : tri m z q u v w = 0 := congrFun (congrFun (congrFun hz u) v) w
  rw [value] at eq
  rw [value]
  change _ = (0 : K)
  linear_combination -eq

theorem point_zero (hz : z ∈ Submodule.span K {m}) (q : V K) : tri m z q = 0 := by
  obtain ⟨c,rfl⟩ := Submodule.mem_span_singleton.mp hz
  funext u v w
  rw [value]
  change _ = (0 : K)
  simp only [smul_dotProduct,smul_eq_mul]
  ring

variable (W : Submodule K (X → Triples K)) [Module.Finite K W]
    (size : finrank K W ≤ 3) (mn : m ≠ 0) (pn : p ≠ 0)
    (left : (bundle m r).range ≤ W) (right : (bundle p s).range ≤ W)
    (live : ∃ h, r h ∉ Submodule.span K {m})
include size mn pn left right live

theorem share (h : X) (zero : r h ∈ Submodule.span K {m}) :
    s h ∈ Submodule.span K {p} := by
  by_contra out
  let test : W →ₗ[K] Triples K := (LinearMap.proj h).domRestrict W
  have lo : (tri p (s h)).range ≤ test.range := by
    rintro _ ⟨q,rfl⟩
    exact ⟨⟨bundle p s q,right ⟨q,rfl⟩⟩,rfl⟩
  have hi : (bundle m r).range ≤ test.ker.map W.subtype := by
    rintro _ ⟨q,rfl⟩
    refine ⟨⟨bundle m r q,left ⟨q,rfl⟩⟩,LinearMap.mem_ker.mpr ?_,rfl⟩
    exact point_zero zero q
  obtain ⟨k,hk⟩ := live
  have a := Submodule.finrank_mono lo
  have b := (Submodule.finrank_map_le (LinearMap.proj k) (bundle m r).range).trans
    (Submodule.finrank_mono hi)
  rw [project,rank_two mn hk,Submodule.finrank_map_subtype_eq] at b
  rw [rank_two pn out] at a
  have := test.finrank_range_add_finrank_ker
  omega

omit live in
theorem plane (sep : p ∉ Submodule.span K {m})
    (other : ∃ h, s h ∉ Submodule.span K {p}) :
    ∃ q ∉ Submodule.span K {m}, ∀ h, r h ∈ pairSpace m q := by
  by_cases small : (bundle m r).ker ≤ Submodule.span K {m}
  · have lo := Submodule.finrank_mono small
    rw [finrank_span_singleton mn] at lo
    have d := (bundle m r).finrank_range_add_finrank_ker
    rw [show finrank K (V K) = 4 by simp [V]] at d
    have eq := Submodule.eq_of_le_of_finrank_le left (by omega)
    have back : (bundle p s).range ≤ (bundle m r).range := right.trans eq.ge
    have apart : m ∉ Submodule.span K {p} := by
      intro e
      have inc := (Submodule.span_singleton_le_iff_mem _ _).mpr e
      have same := Submodule.eq_of_le_of_finrank_le inc
        (by rw [finrank_span_singleton pn,finrank_span_singleton mn])
      exact sep (same.ge (Submodule.mem_span_singleton_self _))
    refine ⟨p,sep,?_⟩
    intro h
    by_cases zero : r h ∈ Submodule.span K {m}
    · exact Submodule.mem_sup_left zero
    have act : s h ∉ Submodule.span K {p} :=
      fun h' => zero (share W size pn mn right left other h h')
    have sub := Submodule.map_mono (f:=LinearMap.proj h) back
    rw [project,project] at sub
    have same := Submodule.eq_of_le_of_finrank_le sub
      (by rw [rank_two mn zero,rank_two pn act])
    rw [pairSpace,sup_comm]
    exact plane_of_le pn apart same.ge
  obtain ⟨q,hq,out⟩ := Set.not_subset.mp small
  exact ⟨q,out,fun h => shift mn out (congrFun (LinearMap.mem_ker.mp hq) h)⟩

end
end Length39.Alt

#print axioms Length39.Alt.plane

/-! The crossed rank inequality supplies two active labels on
different directions. Their common vanishing plane contradicts thinness. -/
namespace Length39.Alt
open Matrix Module MMRank Projection44 Rank38 Square39 Moving39 Rank344 Five39 High39
open High39.Last High39.Growth High39.Planes Length39.Second
noncomputable section
variable {K I : Type*} [Field K] [Fintype I]
variable {a : Square K I} {η : V K} {S : Set (V K)} {n : ℕ}


def twist (D : End K (V K)) : End K (V K) :=
  (dotProductEquiv K (Fin 4)).symm.toLinearMap.comp
    (D.dualMap.comp (dotProductEquiv K (Fin 4)).toLinearMap)

theorem twist_apply (D : End K (V K)) (x y : V K) :
    twist D x ⬝ᵥ y = x ⬝ᵥ D y :=
  DFunLike.congr_fun ((dotProductEquiv K (Fin 4)).apply_symm_apply
    (D.dualMap (dotProductEquiv K (Fin 4) x))) y

variable {D : End K (V K)} {i j : I}
abbrev rows (a : Square K I) (D : End K (V K)) (i : I) :=
  (twist D).comp (a.V i).vecMulLinear

abbrev fieldRows (a : Square K I) (η : V K) (D : End K (V K)) (i : I) (h : F η) :=
  rows a D i h.val

def Active (a : Square K I) (η : V K) (D : End K (V K)) (i : I) : Prop :=
  ∃ h : F η, fieldRows a η D i h ∉ Submodule.span K {pts a η i}

theorem one_row (inj : Function.Injective D) (mn : pts a η i ≠ 0)
    (H : Submodule K (V K))
    (low : ∀ x ∈ H, rows a D i x ∈ Submodule.span K {pts a η i}) :
    finrank K (rowImage a i H) ≤ 1 := by
  have it : Function.Injective (twist D) :=
    (dotProductEquiv K (Fin 4)).symm.injective.comp
      ((LinearMap.dualMap_injective_iff.mpr (LinearMap.injective_iff_surjective.mp inj)).comp
      (dotProductEquiv K (Fin 4)).injective)
  have le : (rowImage a i H).map (twist D) ≤ Submodule.span K {pts a η i} := by
    rintro _ ⟨_,⟨v,hv,rfl⟩,rfl⟩
    exact low _ hv
  rw [(Submodule.equivMapOfInjective _ it _).finrank_eq]
  exact (Submodule.finrank_mono le).trans_eq (finrank_span_singleton mn)

variable (A : Data a η S n) (inj : Function.Injective D)
include A inj

theorem many : 5 ≤ {i | Active a η D i}.ncard := by
  classical
  let L := {i | Active a η D i}
  have d : finrank K (F η) = 3 := Nat.add_right_cancel (hyper_dim _ A.win.prep.hη)
  have le : ∑ i, finrank K (rowImage a i (F η)) ≤
      ∑ i : I, (1 + if i ∈ L then 2 else 0) := by
    apply Finset.sum_le_sum
    intro i _
    split
    · exact (Submodule.finrank_map_le _ _).trans_eq d
    next h =>
      apply one_row inj (pts_nonzero A.win.prep i)
      exact fun x hx => by_contra (fun out => h ⟨⟨x,hx⟩,out⟩)
  have total := (Moving39.crossed a _).trans le
  rw [d,Finset.sum_add_distrib] at total
  have count : (∑ i, if i ∈ L then 2 else (0 : ℕ)) = L.ncard * 2 := by
    rw [← Finset.sum_filter,Finset.sum_const,smul_eq_mul]
    congr 1
    exact (Set.ncard_coe_finset (Finset.univ.filter (fun i => i ∈ L))).symm.trans
      (congrArg Set.ncard (by ext;simp))
  rw [count,Finset.sum_const,Finset.card_univ,A.size,smul_eq_mul] at total
  change 5 ≤ L.ncard
  omega

theorem pair [Infinite K] (rect : RectBound K 3 33) :
    ∃ i j, Active a η D i ∧ Active a η D j ∧ pts a η j ∉ Submodule.span K {pts a η i} := by
  let L := {i | Active a η D i}
  have lo : 5 ≤ L.ncard := many A inj
  obtain ⟨i,hi⟩ := (Set.ncard_pos (Set.toFinite L)).mp (show 0 < L.ncard by omega)
  by_contra! common
  have le : L.ncard ≤ 3 := by
    apply Four.small_class rect A i hi
    intro j hj
    obtain ⟨k,hk⟩ := Submodule.mem_span_singleton.mp (common i j hi hj)
    obtain ⟨u,hu⟩ := unit_row A.win.prep
    have e : u ⬝ᵥ pts a η j = 1 := by rw [← words_apply,hu];rfl
    rw [← hk,dotProduct_smul,← words_apply,hu] at e
    have one : k = 1 := by simpa using e
    intro v
    rw [words_apply,words_apply,← hk,one,one_smul]
  omega

theorem no_common (H : Submodule K (V K)) (d : finrank K H = 2) (sub : H ≤ F η)
    (all : ∀ i, ∀ x ∈ H, rows a D i x ∈ Submodule.span K {pts a η i}) : False := by
  apply A.thin H d sub
  intro i
  have eq := count_kernel (a.V i).vecMulLinear H
  have lo := one_row inj (pts_nonzero A.win.prep i) H (all i)
  rw [d] at eq
  change finrank K (H.map (a.V i).vecMulLinear) ≤ 1 at lo
  intro e
  change H ⊓ (a.V i).vecMulLinear.ker = ⊥ at e
  rw [e,finrank_bot,add_zero] at eq
  exact (by decide : ¬(2:ℕ) ≤ 1) (eq.ge.trans lo)

end
end Length39.Alt

#print axioms Length39.Alt.pair
#print axioms Length39.Alt.no_common

/-! A plane of scalar values on one active label determines a
two-dimensional subspace of common zeros for all the labels. -/
namespace Length39.Alt
open Matrix Module MMRank Projection44 Rank38 Square39 Moving39 Rank344 Five39 High39
open High39.Last High39.Growth High39.Planes Length39.Second
noncomputable section
variable {K I : Type*} [Field K] [Fintype I]
variable {a : Square K I} {η : V K} {S : Set (V K)} {n : ℕ}



theorem no_small [Infinite K] (A : Data a η S n) (rect : RectBound K 3 33)
    (D : End K (V K)) (inj : Function.Injective D)
    (W : Submodule K (F η → Triples K)) [Module.Finite K W]
    (size : finrank K W ≤ 3)
    (sub : ∀ i, (bundle (pts a η i) (fieldRows a η D i)).range ≤ W) : False := by
  obtain ⟨i,j,hi,hj,sep⟩ := pair A inj rect
  have mn := pts_nonzero A.win.prep i
  have pn := pts_nonzero A.win.prep j
  obtain ⟨q,out,le⟩ := plane W size mn pn (sub i) (sub j) sep hj
  obtain ⟨u,qu,van⟩ := separate_row _ _ out
  let T := (dotProductBilin K K u).comp (rows a D i)
  have zero (x : F η) (tx : T x.val = 0) :
      fieldRows a η D i x ∈ Submodule.span K {pts a η i} := by
    obtain ⟨y,hy,z,hz,eq⟩ := Submodule.mem_sup.mp (le x)
    obtain ⟨k,rfl⟩ := Submodule.mem_span_singleton.mp hz
    have val : fieldRows a η D i x ⬝ᵥ u = 0 := (dotProduct_comm _ _).trans tx
    rw [← eq,add_dotProduct,smul_dotProduct,van _ hy,zero_add,smul_eq_mul] at val
    rw [← eq,(mul_eq_zero.mp val).resolve_right qu,zero_smul,add_zero]
    exact hy
  let H := F η ⊓ T.ker
  have dim : finrank K H = 2 := by
    obtain ⟨x,hx⟩ := hi
    have pos := Submodule.one_le_finrank_iff.mpr (((F η).map T).ne_bot_iff.mpr
      ⟨T x.val,⟨x.val,x.property,rfl⟩,fun h => hx (zero x h)⟩)
    have cap := ((F η).map T).finrank_le
    rw [finrank_self] at cap
    have eq := count_kernel T (F η)
    have df : finrank K (F η) = 3 := Nat.add_right_cancel (hyper_dim _ A.win.prep.hη)
    rw [df,le_antisymm cap pos] at eq
    exact Nat.add_left_cancel (show 1 + finrank K H = 1 + 2 from eq)
  apply no_common A inj H dim inf_le_left
  intro k x hx
  exact share W size mn (pts_nonzero A.win.prep k) (sub i) (sub k) hi ⟨x,hx.1⟩
    (zero _ (LinearMap.mem_ker.mp hx.2))

end
end Length39.Alt

#print axioms Length39.Alt.no_small

/-! Total alternation factors through the second quotient. The first
quotient uses the given symmetry. The second uses commutativity of
the first two factors before taking the residual. -/
namespace Length39.Alt
open Matrix Module MMRank Projection44 Rank38 Square39 Moving39 Rank344 Five39 High39
open High39.Last High39.Growth High39.Planes Length39.Second
noncomputable section
variable {K I : Type*} [Field K] [Fintype I]
variable {a : Square K I} {η : V K} {S : Set (V K)} {n : ℕ}


open scoped Classical
attribute [local instance] Second.remGroup Second.famGroup

def skew (D : End K (V K)) (u v : V K) : M4 K →ₗ[K] K where
  toFun C := (u ᵥ* C) ⬝ᵥ D v - (v ᵥ* C) ⬝ᵥ D u
  map_add' := by intro C E;rw [vecMul_add,vecMul_add,add_dotProduct,add_dotProduct];ring
  map_smul' := by
    intro k C
    rw [vecMul_smul,vecMul_smul,smul_dotProduct,smul_dotProduct,smul_sub,RingHom.id_apply]

def Sym (a : Square K I) (η : V K) (D : End K (V K)) : Prop :=
  ∀ C ∈ Rank344.Phys a η, ∀ u v : V K, (u ᵥ* C) ⬝ᵥ D v = (v ᵥ* C) ⬝ᵥ D u

variable {D : End K (V K)} (sym : Sym a η D)

def descend (u v : V K) : (M4 K ⧸ Rank344.Phys a η) →ₗ[K] K :=
  (Rank344.Phys a η).liftQ (skew D u v) (fun C hc =>
    LinearMap.mem_ker.mpr (sub_eq_zero.mpr (sym C hc u v)))

theorem descend_eq (u v : V K) (C : M4 K) :
    descend sym u v ((Rank344.Phys a η).mkQ C) =
      (u ᵥ* C) ⬝ᵥ D v - (v ᵥ* C) ⬝ᵥ D u := rfl

def cyclic : Family a η →ₗ[K] (F η → Triples K) where
  toFun x h u v w :=
    descend sym v w (x u h) + descend sym w u (x v h) + descend sym u v (x w h)
  map_add' := by
    intro x y
    funext h u v w
    simp only [LinearMap.add_apply,Pi.add_apply,map_add]
    ring
  map_smul' := by
    intro k x
    funext h u v w
    simp only [LinearMap.smul_apply,Pi.smul_apply,map_smul,smul_add,RingHom.id_apply]

theorem vanishes : images a η ≤ (cyclic sym).ker := by
  rintro _ ⟨x,rfl⟩
  apply LinearMap.mem_ker.mpr
  funext h u v w
  let R := (Rank344.Phys a η).mkQ
  let Y := firstPass a η x
  change descend sym v w (R (Y u h)) + descend sym w u (R (Y v h)) +
    descend sym u v (R (Y w h)) = 0
  unfold R Y
  rw [descend_eq,descend_eq,descend_eq,Second.symmetric a η x h v u,
    Second.symmetric a η x h w u,Second.symmetric a η x h w v]
  ring

def fold : Target a η →ₗ[K] (F η → Triples K) :=
  (images a η).liftQ (cyclic sym) (vanishes sym)

theorem fold_eq (q : V K) (x : I → K) (h : F η) (u v w : V K) :
    fold sym (Second.delta a η q x) h u v w =
      (q ⬝ᵥ u) * skew D v w (Second.measure a η x h) +
      (q ⬝ᵥ v) * skew D w u (Second.measure a η x h) +
      (q ⬝ᵥ w) * skew D u v (Second.measure a η x h) := by
  let z := (Rank344.Phys a η).mkQ (Second.measure a η x h)
  change descend sym v w ((q ⬝ᵥ u) • z) + descend sym w u ((q ⬝ᵥ v) • z) +
    descend sym u v ((q ⬝ᵥ w) • z) = _
  rw [map_smul,map_smul,map_smul]
  rfl

theorem atom_eq (D : End K (V K)) (i : I) (h : F η) (u v : V K) :
    skew D u v (Second.measure a η (Pi.single i 1) h) =
      (pts a η i ⬝ᵥ u)*(fieldRows a η D i h ⬝ᵥ v) -
      (pts a η i ⬝ᵥ v)*(fieldRows a η D i h ⬝ᵥ u) := by
  have one : Second.measure a η (Pi.single i 1) = atom a η i := by
    simp [Second.measure,Fintype.linearCombination_apply,Pi.single_apply]
  rw [one]
  change (u ᵥ* vecMulVec (pts a η i) (h.val ᵥ* a.V i)) ⬝ᵥ D v -
    (v ᵥ* vecMulVec (pts a η i) (h.val ᵥ* a.V i)) ⬝ᵥ D u = _
  rw [vecMul_vecMulVec,vecMul_vecMulVec,smul_dotProduct,smul_dotProduct,
    dotProduct_comm u (pts a η i),dotProduct_comm v (pts a η i),
    ← twist_apply,← twist_apply D _ u]
  rfl

theorem sub (i : I) :
    (bundle (pts a η i) (fieldRows a η D i)).range ≤ (space a η).map (fold sym) := by
  rintro _ ⟨q,rfl⟩
  refine ⟨_,lies a η q ⟨Pi.single i 1,rfl⟩,?_⟩
  funext h u v w
  change fold sym (Second.delta a η q (Pi.single i 1)) h u v w =
    tri (pts a η i) (fieldRows a η D i h) q u v w
  rw [fold_eq,atom_eq,atom_eq,atom_eq,value]

end
end Length39.Alt

#print axioms Length39.Alt.sub

/-! An invertible symmetrizer rules out a three-dimensional
alternating quotient in a normalized length-39 algorithm. -/
namespace Length39
open Matrix Module MMRank Projection44 Rank38 Square39 Moving39 Rank344 Five39 High39
noncomputable section
variable {K I : Type*} [Field K] [Fintype I]
variable {a : Square K I} {η : V K} {S : Set (V K)} {n : ℕ}

attribute [local instance] Second.remGroup Second.famGroup

theorem no_symmetric_full [Infinite K] (A : Data a η S n) (rect : RectBound K 3 33)
    (small : finrank K (Second.space a η) ≤ 3)
    (D : End K (V K)) (inj : Function.Injective D)
    (sym : ∀ C ∈ Rank344.Phys a η, ∀ u v : V K,
      (u ᵥ* C) ⬝ᵥ D v = (v ᵥ* C) ⬝ᵥ D u) : False := by
  have good : Alt.Sym a η D := sym
  exact Alt.no_small A rect D inj ((Second.space a η).map (Alt.fold good))
    ((Submodule.finrank_map_le _ _).trans small) (Alt.sub good)

end
end Length39
#print axioms Length39.no_symmetric_full
