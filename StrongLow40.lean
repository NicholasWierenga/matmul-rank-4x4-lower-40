module

public import LowEval40
public import PlanePair40

@[expose] public section

/-! A minimal subspace on which all evaluations are singular
can be tested against finitely many proper subspaces at once. -/
namespace Length39.Small.Low
open Matrix Module MMRank Projection44 Rank38 Square39 Moving39 High39 Three SixLimit
noncomputable section
open scoped Classical
variable {K I : Type*} [Field K] [Fintype I]
variable {a : Square K I} {η f : V K} {J : Chart K} {R : Test K}
variable {B C : Submodule K (Chart K)}

namespace Thin
variable {U X Y : Type*} [AddCommGroup U] [Module K U] [FiniteDimensional K U]
  [AddCommGroup X] [Module K X] [FiniteDimensional K X]
  [AddCommGroup Y] [Module K Y]
variable (A : U →ₗ[K] X →ₗ[K] Y)


omit [FiniteDimensional K U] in
theorem meet [Infinite K] {S T : Set U} (s : OpenLine K S) (t : OpenLine K T)
    (hs : S.Nonempty) (ht : T.Nonempty) : (S ∩ T).Nonempty := by
  obtain ⟨x,hx⟩ := hs
  obtain ⟨y,hy⟩ := ht
  have inj : Function.Injective (fun a : K => 1-a) := by
    intro a b e
    change (1 : K)-a=1-b at e
    exact sub_right_inj.mp e
  have exc := (s x hx (y-x)).union ((t y hy (x-y)).preimage inj.injOn)
  obtain ⟨c,hc⟩ := exc.exists_notMem
  refine ⟨x+c • (y-x),by_contra (fun h => hc (Or.inl h)),?_⟩
  have eq : x+c • (y-x) = y+(1-c) • (x-y) := by module
  rw [eq]
  exact by_contra (fun h => hc (Or.inr h))

omit [FiniteDimensional K U] in
theorem meet_all [Infinite K] {ι : Type*} [Fintype ι] (T : Set U)
    (op : OpenLine K T) (ne : T.Nonempty)
    (W : ι → Set U) (ow : ∀ i, OpenLine K (W i)) (nw : ∀ i, (W i).Nonempty) :
    ∃ u ∈ T, ∀ i, u ∈ W i := by
  suffices h : ∀ s : Finset ι, ∀ T : Set U, OpenLine K T → T.Nonempty →
      ∃ u ∈ T, ∀ i ∈ s, u ∈ W i by
    obtain ⟨u,hu,hw⟩ := h Finset.univ T op ne
    exact ⟨u,hu,fun i => hw i (Finset.mem_univ _)⟩
  intro s
  induction s using Finset.induction_on with
  | empty => intro Z _ n;obtain ⟨x,hx⟩ := n;exact ⟨x,hx,by simp⟩
  | @insert i s _ ih =>
    intro Z z n
    obtain ⟨u,⟨hu,hi⟩,hs⟩ := ih (Z ∩ W i) (z.inter (ow i)) (meet z (ow i) n (nw i))
    refine ⟨u,hu,?_⟩
    intro j hj
    rcases Finset.mem_insert.mp hj with rfl|h
    · exact hi
    exact hs j h

def Fails (C : Submodule K X) : Prop := ∀ u, ∃ x ∈ C, x ≠ 0 ∧ A u x = 0

structure Least (C : Submodule K X) : Prop where
  fail : Fails A C
  safe : ∀ D < C, ∃ u, ∀ x ∈ D, A u x = 0 → x = 0

omit [FiniteDimensional K U] in
theorem minimal (bad : Fails A ⊤) : ∃ C, Least A C := by
  have e : ∃ n, ∃ C : Submodule K X, Fails A C ∧ finrank K C = n := ⟨_,⊤,bad,rfl⟩
  obtain ⟨C,hC,dC⟩ := Nat.find_spec e
  refine ⟨C,hC,?_⟩
  intro D hd
  by_contra! no
  have low := Nat.find_min' e (m:=finrank K D)
    ⟨D,fun u => by obtain ⟨x,hx,z,n⟩ := no u;exact ⟨x,hx,n,z⟩,rfl⟩
  exact (not_lt.mpr (dC.le.trans low)) (Submodule.finrank_lt_finrank_of_lt hd)

end Thin

end
end Length39.Small.Low

#print axioms Length39.Small.Low.Thin.minimal

namespace Length39.Small.Low
open Matrix Module MMRank Projection44 Rank38 Square39 Moving39 High39 Three SixLimit
noncomputable section
open scoped Classical
variable {K I : Type*} [Field K] [Fintype I]
variable {a : Square K I} {η f : V K} {J : Chart K} {R : Test K}
variable {B C : Submodule K (Chart K)}

namespace Thin
variable {U X Y : Type*} [AddCommGroup U] [Module K U] [FiniteDimensional K U]
  [AddCommGroup X] [Module K X] [FiniteDimensional K X]
  [AddCommGroup Y] [Module K Y]
variable (A : U →ₗ[K] X →ₗ[K] Y)


variable {A} {C : Submodule K X}
variable {T : Set U}

omit [FiniteDimensional K U] in
theorem Least.narrow (L : Least A C) {D : Submodule K C} (out : D ≠ ⊤) :
    ∃ W : Set U, OpenLine K W ∧ W.Nonempty ∧
      ∀ u ∈ W, ∀ x ∈ D, A u x.val = 0 → x = 0 := by
  have lt : D.map C.subtype < C := by
    apply lt_of_le_not_ge
    · rintro _ ⟨x,_,rfl⟩
      exact x.property
    intro back
    apply out
    apply top_unique
    intro x _
    obtain ⟨y,hy,e⟩ := back x.property
    exact (show y = x from Subtype.ext e) ▸ hy
  obtain ⟨u,hu⟩ := L.safe _ lt
  let F := A.compl₂ (C.subtype.comp D.subtype)
  have inj : Function.Injective (F u) := by
    apply (injective_iff_map_eq_zero _).mpr
    intro x hx
    exact Subtype.ext (Subtype.ext (hu _ ⟨x.val,x.property,rfl⟩ hx))
  refine ⟨_,kernel_open F 0,⟨u,?_⟩,?_⟩
  · change finrank K (F u).ker ≤ 0
    rw [LinearMap.ker_eq_bot.mpr inj,finrank_bot]
  intro v hv x hx z
  change finrank K (F v).ker ≤ 0 at hv
  have e := Submodule.finrank_eq_zero.mp (Nat.eq_zero_of_le_zero hv)
  have h : (⟨x,hx⟩ : D) ∈ (F v).ker := z
  rw [e,Submodule.mem_bot] at h
  exact congrArg Subtype.val h

omit [FiniteDimensional K U] in
theorem Least.witness (L : Least A C) (u : U)
    (tiny : finrank K (A u).ker ≤ 1)
    (bad : ∃ x : X, x ≠ 0 ∧ A u x = 0 ∧ finrank K (A.flip x).range ≤ 1) :
    ∃ x : C, x ≠ 0 ∧ A u x.val = 0 ∧ finrank K (A.flip x.val).range ≤ 1 := by
  obtain ⟨x,hx,xn,z⟩ := L.fail u
  have e : Submodule.span K {x} = (A u).ker := Submodule.eq_of_le_of_finrank_le
    ((Submodule.span_singleton_le_iff_mem _ _).mpr z)
    (by rw [finrank_span_singleton xn];exact tiny)
  obtain ⟨y,yn,zy,low⟩ := bad
  have sub : (A u).ker ≤ C := e.ge.trans ((Submodule.span_singleton_le_iff_mem _ _).mpr hx)
  exact ⟨⟨y,sub zy⟩,fun h => yn (congrArg Subtype.val h),zy,low⟩

omit [FiniteDimensional K U] in
theorem Least.basis [Infinite K] (L : Least A C) (op : OpenLine K T) (ne : T.Nonempty)
    (bad : ∀ u ∈ T, ∃ x : C, x ≠ 0 ∧ A u x.val = 0 ∧ finrank K (A.flip x.val).range ≤ 1) :
    ∃ s : Set C, ∃ b : Basis s K C, ∀ i, finrank K (A.flip (b i).val).range ≤ 1 := by
  let S := {x : C | finrank K (A.flip x.val).range ≤ 1}
  have span : Submodule.span K S = ⊤ := by
    by_contra out
    obtain ⟨W,ow,nw,inj⟩ := L.narrow out
    obtain ⟨u,h,w⟩ := meet op ow ne nw
    obtain ⟨x,xn,hx,low⟩ := bad u h
    exact xn (inj u w x (Submodule.subset_span low) hx)
  obtain ⟨s,sub,h,ind⟩ := exists_linearIndependent K S
  have top : ⊤ ≤ Submodule.span K (Set.range (Subtype.val : s → C)) := by
    rw [Subtype.range_coe,h,span]
  let b := Basis.mk ind top
  refine ⟨s,b,?_⟩
  intro i
  rw [show b i = i.val from Basis.mk_apply ind top i]
  exact sub i.property

omit [FiniteDimensional K U] in
theorem Least.all_nonzero [Infinite K] (L : Least A C) (op : OpenLine K T) (ne : T.Nonempty)
    (bad : ∀ u ∈ T, ∃ x : C, x ≠ 0 ∧ A u x.val = 0 ∧ finrank K (A.flip x.val).range ≤ 1)
    {ι : Type*} [Fintype ι] (b : Basis ι K C) :
    ∃ x : C, finrank K (A.flip x.val).range ≤ 1 ∧ ∀ i, b.repr x i ≠ 0 := by
  have nz (i : ι) : (b.coord i).ker ≠ ⊤ := by
    intro e
    have h : b i ∈ (b.coord i).ker := by rw [e];trivial
    rw [LinearMap.mem_ker,Basis.coord_apply,Basis.repr_self,Finsupp.single_eq_same] at h
    exact one_ne_zero h
  choose W ow nw inj using fun i => L.narrow (nz i)
  obtain ⟨u,hu,h⟩ := meet_all T op ne W ow nw
  obtain ⟨x,xn,hx,low⟩ := bad u hu
  exact ⟨x,low,fun i e => xn (inj i _ (h i) _ e hx)⟩

end Thin

end
end Length39.Small.Low

#print axioms Length39.Small.Low.Thin.Least.all_nonzero

namespace Length39.Small.Low
open Matrix Module MMRank Projection44 Rank38 Square39 Moving39 High39 Three SixLimit
noncomputable section
open scoped Classical
variable {K I : Type*} [Field K] [Fintype I]
variable {a : Square K I} {η f : V K} {J : Chart K} {R : Test K}
variable {B C : Submodule K (Chart K)}

namespace Thin
variable {U X Y : Type*} [AddCommGroup U] [Module K U] [FiniteDimensional K U]
  [AddCommGroup X] [Module K X] [FiniteDimensional K X]
  [AddCommGroup Y] [Module K Y]
variable (A : U →ₗ[K] X →ₗ[K] Y)


variable {A} {C : Submodule K X}

theorem scalar (T : U →ₗ[K] Y) (v : U)
    (low : finrank K T.range ≤ 1) (nz : T v ≠ 0) :
    ∃ p : U →ₗ[K] K, ∀ w, T w = p w • T v := by
  let M := (LinearMap.id (M:=K) (R:=K)).smulRight (T v)
  have inj : Function.Injective M := by
    apply (injective_iff_map_eq_zero _).mpr
    intro x z
    exact (smul_eq_zero.mp (show x • T v = 0 from z)).resolve_right nz
  obtain ⟨g,hg⟩ := M.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr inj)
  have e : Submodule.span K {T v} = T.range := Submodule.eq_of_le_of_finrank_le
    ((Submodule.span_singleton_le_iff_mem _ _).mpr ⟨v,rfl⟩)
    (by rw [finrank_span_singleton nz];exact low)
  refine ⟨g.comp T,?_⟩
  intro w
  obtain ⟨k,hk⟩ := Submodule.mem_span_singleton.mp (e.ge ⟨w,rfl⟩)
  have q : g (T w) = k := by rw [← hk];exact DFunLike.congr_fun hg k
  rw [LinearMap.comp_apply,q,hk]

theorem kill_basis {ι : Type*} [Fintype ι] (b : Basis ι K C)
    (low : ∀ i, finrank K (A.flip (b i).val).range ≤ 1)
    (x : C) (dx : finrank K (A.flip x.val).range ≤ 1)
    (nz : ∀ i, b.repr x i ≠ 0) (v : U) (tiny : finrank K (A v).ker ≤ 1)
    (live : ∀ i, A v (b i).val ≠ 0) (dim : finrank K U = 3) :
    ∃ u : U, u ≠ 0 ∧ C ≤ (A u).ker := by
  choose p hp using fun i => scalar (A.flip (b i).val) v (low i) (live i)
  let q : U →ₗ[K] (ι → K) := LinearMap.pi fun i => b.repr x i • p i
  let D := b.equivFun.symm.toLinearMap.comp q
  let M := C.subtype.comp D
  have comp : (A v).comp M = A.flip x.val := by
    apply LinearMap.ext
    intro w
    change A v (C.subtype (b.equivFun.symm (q w))) = A w (C.subtype x)
    conv_rhs => rw [← b.sum_repr x]
    rw [Basis.equivFun_symm_apply,map_sum,map_sum,map_sum,map_sum]
    apply Finset.sum_congr rfl
    intro i _
    change A v (C.subtype ((b.repr x i * p i w) • b i)) =
      A w (C.subtype (b.repr x i • b i))
    have e : A w (b i).val = p i w • A v (b i).val := hp i w
    rw [map_smul,map_smul,map_smul,map_smul,mul_smul]
    exact congrArg (fun y => b.repr x i • y) e.symm
  have bound := count_kernel (A v) M.range
  rw [← LinearMap.range_comp,comp] at bound
  have lim := (Submodule.finrank_mono (show M.range ⊓ (A v).ker ≤ (A v).ker from
    inf_le_right)).trans tiny
  have non : M.ker ≠ ⊥ := by
    intro e
    have h := LinearMap.finrank_range_of_inj (LinearMap.ker_eq_bot.mp e)
    omega
  obtain ⟨u,hu,un⟩ := M.ker.ne_bot_iff.mp non
  have d : b.equivFun.symm (q u) = 0 := Subtype.ext (LinearMap.mem_ker.mp hu)
  have z : q u = 0 := b.equivFun.symm.injective (d.trans b.equivFun.symm.map_zero.symm)
  have kill : (A u).domRestrict C = 0 := by
    apply b.ext
    intro i
    have eq : b.repr x i * p i u = 0 := congrFun z i
    have e : A u (b i).val = p i u • A v (b i).val := hp i u
    rw [(mul_eq_zero.mp eq).resolve_left (nz i),zero_smul] at e
    exact e
  exact ⟨u,un,fun y hy => DFunLike.congr_fun kill (⟨y,hy⟩ : C)⟩

end Thin

end
end Length39.Small.Low

#print axioms Length39.Small.Low.Thin.kill_basis

namespace Length39.Small.Low
open Matrix Module MMRank Projection44 Rank38 Square39 Moving39 High39 Three SixLimit
noncomputable section
open scoped Classical
variable {K I : Type*} [Field K] [Fintype I]
variable {a : Square K I} {η f : V K} {J : Chart K} {R : Test K}
variable {B C : Submodule K (Chart K)}

namespace Thin
variable {U X Y : Type*} [AddCommGroup U] [Module K U] [FiniteDimensional K U]
  [AddCommGroup X] [Module K X] [FiniteDimensional K X]
  [AddCommGroup Y] [Module K Y]
variable (A : U →ₗ[K] X →ₗ[K] Y)


variable {A}

theorem line_case [Infinite K] (dim : finrank K U = 3)
    (free : ∀ x, (∀ u, A u x = 0) → x = 0)
    (large : ∀ u, u ≠ 0 → finrank K (A u).ker ≤ 2)
    (sing : Fails A ⊤)
    (T : Set U) (op : OpenLine K T) (ne : T.Nonempty)
    (tiny : ∀ u ∈ T, finrank K (A u).ker ≤ 1)
    (bad : ∀ u ∈ T, ∃ x : X, x ≠ 0 ∧ A u x = 0 ∧ finrank K (A.flip x).range ≤ 1) :
    ∃ (C : Submodule K X) (L : Submodule K Y), finrank K C = 2 ∧ finrank K L = 1 ∧
      ∀ u, C.map (A u) ≤ L := by
  obtain ⟨C,hC⟩ := minimal A sing
  have high : 2 ≤ finrank K C := by
    by_contra! low
    obtain ⟨x,hx,xn,_⟩ := hC.fail 0
    apply xn
    apply free
    intro u
    obtain ⟨y,hy,yn,z⟩ := hC.fail u
    have e : Submodule.span K {y} = C := Submodule.eq_of_le_of_finrank_le
      ((Submodule.span_singleton_le_iff_mem _ _).mpr hy)
      (by rw [finrank_span_singleton yn];exact Nat.le_of_lt_succ low)
    have sub : Submodule.span K {y} ≤ (A u).ker := (Submodule.span_singleton_le_iff_mem _ _).mpr z
    exact sub (e.ge hx)
  have witness := fun u hu => hC.witness u (tiny u hu) (bad u hu)
  obtain ⟨s,b,low⟩ := hC.basis op ne witness
  let _ : Fintype s := FiniteDimensional.fintypeBasisIndex b
  obtain ⟨x,dx,nz⟩ := hC.all_nonzero op ne witness b
  have proper (i : s) : (A.flip (b i).val).ker ≠ ⊤ := by
    intro e
    apply b.ne_zero i
    refine Subtype.ext (free _ ?_)
    intro w
    exact DFunLike.congr_fun (LinearMap.ker_eq_top.mp e) w
  obtain ⟨v,hv,live⟩ := op.avoid ne _ proper
  obtain ⟨u,un,kill⟩ := kill_basis b low x dx nz v (tiny v hv) live dim
  have dC := le_antisymm ((Submodule.finrank_mono kill).trans (large u un)) high
  let D := A.compl₂ C.subtype
  have small (v : U) : finrank K (D v).range ≤ 1 := by
    obtain ⟨y,hy,yn,z⟩ := hC.fail v
    have nz : (D v).ker ≠ ⊥ := (D v).ker.ne_bot_iff.mpr
      ⟨⟨y,hy⟩,z,fun e => yn (congrArg Subtype.val e)⟩
    have hi := Submodule.one_le_finrank_iff.mpr nz
    have r := (D v).finrank_range_add_finrank_ker
    omega
  obtain ⟨L,dl,sub⟩ := rank_one_image D high small (fun x h => Subtype.ext (free x.val h))
  refine ⟨C,L,dC,dl,?_⟩
  rintro v _ ⟨y,hy,rfl⟩
  exact sub v ⟨⟨y,hy⟩,rfl⟩

end Thin

end
end Length39.Small.Low

#print axioms Length39.Small.Low.Thin.line_case

namespace Length39.Small.Low
open Matrix Module MMRank Projection44 Rank38 Square39 Moving39 High39 Three SixLimit
noncomputable section
open scoped Classical
variable {K I : Type*} [Field K] [Fintype I]
variable {a : Square K I} {η f : V K} {J : Chart K} {R : Test K}
variable {B C : Submodule K (Chart K)}


theorem rows_separate (x : projected a η J) (kill : ∀ u, chartEval a η J u x = 0) : x = 0 := by
  apply Subtype.ext
  apply rowLinearEquiv.injective
  change rowLinearEquiv x.val = rowLinearEquiv 0
  rw [rowLinearEquiv_apply,map_zero]
  exact LinearMap.ext kill

theorem one_line_impossible
    (ann : ∀ x : V K, (∀ D ∈ SixLimit.sym (projected a η J), ∀ u, x ⬝ᵥ D u = 0) → x = 0)
    {C : Submodule K (projected a η J)} {L : Submodule K (V K)}
    (dc : finrank K C = 2) (dl : finrank K L = 1)
    (sub : ∀ u : P3 K, C.map (chartEval a η J u) ≤ L) : False := by
  obtain ⟨x,hx,xn⟩ := L.ne_bot_iff.mp (Submodule.one_le_finrank_iff.mp dl.ge)
  apply xn
  apply ann x
  intro D d v
  by_contra out
  have line : Submodule.span K {x} = L := Submodule.eq_of_le_of_finrank_le
    ((Submodule.span_singleton_le_iff_mem _ _).mpr hx)
    (by rw [finrank_span_singleton xn,dl])
  let Q := (chartEval a η J v).domRestrict C
  have inj : Function.Injective Q := by
    apply (injective_iff_map_eq_zero _).mpr
    intro z hz
    apply Subtype.ext
    apply rows_separate
    intro w
    have mem := sub w (show chartEval a η J w z.val ∈ C.map (chartEval a η J w)
      from ⟨_,z.property,rfl⟩)
    obtain ⟨t,ht⟩ := Submodule.mem_span_singleton.mp (line.ge mem)
    change v ᵥ* z.val.val = 0 at hz
    change t • x = w ᵥ* z.val.val at ht
    have e := d z.val.val z.val.property w v
    rw [hz,zero_dotProduct,← ht,smul_dotProduct,smul_eq_mul] at e
    change w ᵥ* z.val.val = 0
    rw [← ht,(mul_eq_zero.mp e).resolve_right out,zero_smul]
  have hi : Q.range ≤ L := by
    unfold Q
    rw [LinearMap.range_domRestrict]
    exact sub v
  have lo := Submodule.finrank_mono hi
  rw [LinearMap.finrank_range_of_inj inj,dc,dl] at lo
  contradiction

theorem surj_iff (G : Low a η J R f) (u : P3 K) :
    Function.Surjective (evalH a η J u) ↔ finrank K (chartEval a η J u).ker ≤ 1 := by
  have d := (evalH a η J u).finrank_range_add_finrank_ker
  rw [G.five] at d
  change _ ↔ finrank K (evalH a η J u).ker ≤ 1
  rw [← LinearMap.range_eq_top]
  constructor
  · intro h
    rw [h,finrank_top,show finrank K (V K) = 4 by simp [V]] at d;omega
  intro h
  apply Submodule.eq_of_le_of_finrank_le le_top
  rw [finrank_top,show finrank K (V K) = 4 by simp [V]]
  omega

theorem kernel_limit (G : Low a η J R f) (u : P3 K) (un : u ≠ 0) :
    finrank K (chartEval a η J u).ker ≤ 2 := by
  have h := G.eval_three u un
  have d := (evalH a η J u).finrank_range_add_finrank_ker
  rw [G.five] at d
  change finrank K (evalH a η J u).ker ≤ 2
  omega

theorem all_fail (G : Low a η J R f) : Thin.Fails (chartEval a η J) ⊤ := by
  intro u
  have no : (evalH a η J u).ker ≠ ⊥ := by
    intro z
    have h := LinearMap.finrank_le_finrank_of_injective (LinearMap.ker_eq_bot.mp z)
    rw [G.five,show finrank K (V K) = 4 by simp [V]] at h
    contradiction
  obtain ⟨x,hx,xn⟩ := (evalH a η J u).ker.ne_bot_iff.mp no
  exact ⟨x,trivial,xn,hx⟩

end
end Length39.Small.Low

#print axioms Length39.Small.Low.one_line_impossible

namespace Length39.Small.Low
open Matrix Module MMRank Projection44 Rank38 Square39 Moving39 High39 Three SixLimit
noncomputable section
open scoped Classical
variable {K I : Type*} [Field K] [Fintype I]
variable {a : Square K I} {η f : V K} {J : Chart K} {R : Test K}
variable {B C : Submodule K (Chart K)}


theorem two_sym (G : Low a η J R f) : 2 ≤ finrank K (SixLimit.sym (projected a η J)) := by
  have d := SixLimit.columns_dim (a:=a) (η:=η) G.fn G.rd.hf G.rd.core.hR
  exact G.maps.trans (d.ge.trans (Submodule.finrank_mono (SixLimit.sym_ordinary G.rd G.fn)))

theorem on_open [Infinite K] (G : Low a η J R f)
    (full : ∃ u : P3 K, Function.Surjective (evalH a η J u))
    (ann : ∀ x : V K, (∀ D ∈ SixLimit.sym (projected a η J), ∀ u, x ⬝ᵥ D u = 0) → x = 0)
    (T : Set (P3 K)) (op : OpenLine K T) (ne : T.Nonempty) :
    ∃ u ∈ T, Function.Surjective (evalH a η J u) ∧
      ∀ X ∈ projected a η J, u ᵥ* X = 0 → X ≠ 0 → 2 ≤ finrank K X.vecMulLinear.range := by
  obtain ⟨v,hv⟩ := full
  let A := chartEval a η J
  let U := {u | finrank K (A u).ker ≤ 1}
  have ou : OpenLine K U := kernel_open A 1
  have nu : U.Nonempty := ⟨v,(G.surj_iff v).mp hv⟩
  by_contra! bad
  have each : ∀ u ∈ T ∩ U, ∃ x : projected a η J, x ≠ 0 ∧ A u x = 0 ∧
      finrank K (A.flip x).range ≤ 1 := by
    rintro u ⟨hu,ku⟩
    obtain ⟨X,hX,z,n,l⟩ := bad u hu ((G.surj_iff _).mpr ku)
    have e : A.flip (⟨X,hX⟩ : projected a η J) = X.vecMulLinear := by
      apply LinearMap.ext
      intro w
      exact (vecMulLinear_apply X w).symm
    refine ⟨⟨X,hX⟩,fun h => n (congrArg Subtype.val h),z,?_⟩
    rw [e]
    exact Nat.le_of_lt_succ l
  obtain ⟨C,L,dc,dl,sub⟩ := Thin.line_case (A:=A) (by simp [P3]) rows_separate G.kernel_limit
    G.all_fail (T ∩ U) (op.inter ou) (Thin.meet op ou ne nu) (fun _ h => h.2) each
  exact one_line_impossible ann dc dl sub

end
end Length39.Small.Low

#print axioms Length39.Small.Low.on_open

namespace Length39.Small.Low
open Matrix Module MMRank Projection44 Rank38 Square39 Moving39 High39 Three SixLimit
noncomputable section
open scoped Classical
variable {K I : Type*} [Field K] [Fintype I]
variable {a : Square K I} {η f : V K} {J : Chart K} {R : Test K}
variable {B C : Submodule K (Chart K)}


variable [CharZero K] [IsAlgClosed K]

theorem strong_on (G : Low a η J R f) (rect : RectBound K 3 33)
    (T : Set (P3 K)) (op : OpenLine K T) (ne : T.Nonempty) :
    ∃ u ∈ T, Function.Surjective (evalH a η J u) ∧
      ∀ X ∈ projected a η J, u ᵥ* X = 0 → X ≠ 0 → 2 ≤ finrank K X.vecMulLinear.range :=
  G.on_open (G.onto rect) (Plane.ann_zero (H:=projected a η J) G.eval_three
    (G.onto rect) G.two_sym) T op ne

theorem strong (G : Low a η J R f) (rect : RectBound K 3 33) :
    ∃ u : P3 K, Function.Surjective (evalH a η J u) ∧
      ∀ X ∈ projected a η J, u ᵥ* X = 0 → X ≠ 0 → 2 ≤ finrank K X.vecMulLinear.range := by
  obtain ⟨u,_,p⟩ := G.strong_on rect Set.univ (by intro x hx y; simp) Set.univ_nonempty
  exact ⟨u,p⟩

end
end Length39.Small.Low

#print axioms Length39.Small.Low.strong_on
#print axioms Length39.Small.Low.strong
