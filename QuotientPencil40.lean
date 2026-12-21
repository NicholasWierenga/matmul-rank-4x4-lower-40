module

public import NoFlatWide40
public import WideSingular40
public import StarNozero40
public import NoFixedRowWide40
public import ClassCross40
public import Seventeen40
public import QuotientFull40

@[expose] public section

namespace Length39.QuotientPencil
open Matrix Module MMRank Projection44 Rank38 Square39 Moving39 Rank344 Five39 High39
open High39.Last High39.Growth High39.Planes High39.Tests Length39.Projected
noncomputable section
open scoped Classical
variable {K I J Y : Type*} [Field K] [Fintype J] [AddCommGroup Y] [Module K Y]


/- The equations associated with a basis of label tensors. -/
structure Table (K I J Y : Type*) [Field K] [Fintype J] [AddCommGroup Y] [Module K Y] where
  m : I → Dual K (V K)
  y : I → Dual K Y
  b : J → I
  c : I → J → K
  e : V K
  unit : ∀ i, m i e = 1
  row : ∀ i x z, m i x * y i z = ∑ j, c i j * (m (b j) x * y (b j) z)
  free : ∀ (F : V K →ₗ[K] Y), (∀ i x, y i (F x) = m i x * y i (F e)) → F = 0
  size : Fintype.card J ≤ 17
  dim : finrank K Y = 12

namespace Table
variable (T : Table K I J Y)

abbrev Read (K J : Type*) [Field K] := V K →ₗ[K] J → K

def read : ((V K →ₗ[K] Y) × (J → K)) →ₗ[K] Read K J where
  toFun p :=
    { toFun u j := T.y (T.b j) (p.1 u) + T.m (T.b j) u * p.2 j
      map_add' := by intros;funext j;simp [add_mul];abel
      map_smul' := by intros;funext j;simp;ring }
  map_add' := by
    intros;apply LinearMap.ext;intro u;funext j;simp [mul_add];abel
  map_smul' := by
    intros;apply LinearMap.ext;intro u;funext j;simp;ring

theorem inject : Function.Injective T.read := by
  apply (injective_iff_map_eq_zero _).mpr
  rintro ⟨F,g⟩ h
  have z (x : V K) (j : J) : T.y (T.b j) (F x) = -(T.m (T.b j) x * g j) :=
    eq_neg_of_add_eq_zero_left (show T.y (T.b j) (F x) + T.m (T.b j) x * g j = 0 from
      congrFun (DFunLike.congr_fun h x) j)
  have e : F = 0 := by
    apply T.free
    intro i x
    have h := T.row i T.e (F x)
    rw [T.unit,one_mul] at h
    rw [h,T.row]
    apply Finset.sum_congr rfl
    intro j _
    rw [z,z,T.unit];ring
  subst F
  have eg : g = 0 := by
    funext j
    have k := z T.e j
    simpa [T.unit] using k
  rw [eg];rfl

abbrev holes := T.read.range.dualAnnihilator

theorem budget [FiniteDimensional K Y] : finrank K T.holes ≤ 3 := by
  have h := Subspace.finrank_add_finrank_dualAnnihilator_eq T.read.range
  rw [LinearMap.finrank_range_of_inj T.inject,finrank_prod,finrank_linearMap,
    finrank_linearMap,finrank_fintype_fun_eq_card,T.dim,finrank_fintype_fun_eq_card,Fintype.card_fin] at h
  have := T.size
  unfold holes
  omega

end Table
end
end Length39.QuotientPencil

namespace Length39.QuotientPencil
open Matrix Module MMRank Projection44 Rank38 Square39 Moving39 Rank344 Five39 High39
open High39.Last High39.Growth High39.Planes High39.Tests Length39.Projected
noncomputable section
open scoped Classical
variable {K I J Y : Type*} [Field K] [Fintype J] [AddCommGroup Y] [Module K Y]

namespace Table
variable (T : Table K I J Y)
variable {i k : I} {j : J} {u v : V K}

def curl (i : I) (u : V K) : V K →ₗ[K] Dual K (Read K J) where
  toFun v :=
    { toFun L := ∑ j, T.c i j * (T.m (T.b j) u * L v j - T.m (T.b j) v * L u j)
      map_add' := by
        intro A B;rw [← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl;intro j _;simp;ring
      map_smul' := by
        intro t A;rw [Finset.smul_sum]
        apply Finset.sum_congr rfl;intro j _;simp;ring }
  map_add' := by
    intro x y;apply LinearMap.ext;intro A
    simp only [LinearMap.coe_mk,AddHom.coe_mk,LinearMap.add_apply,map_add,Pi.add_apply,
      ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl;intro j _;ring
  map_smul' := by
    intro t x;apply LinearMap.ext;intro A
    simp only [LinearMap.coe_mk,AddHom.coe_mk,LinearMap.smul_apply,map_smul,Pi.smul_apply,
      RingHom.id_apply,Finset.smul_sum]
    apply Finset.sum_congr rfl;intro j _;simp;ring

theorem curl_mem (hu : T.m i u = 0) (hv : T.m i v = 0) : T.curl i u v ∈ T.holes := by
  apply (Submodule.mem_dualAnnihilator _).mpr
  rintro _ ⟨⟨F,g⟩,rfl⟩
  have e : T.curl i u v (T.read (F,g)) =
      T.m i u * T.y i (F v) - T.m i v * T.y i (F u) := by
    rw [T.row,T.row,← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro j _
    simp [read];ring
  rw [e,hu,hv,zero_mul,zero_mul,sub_self]

def probe (j : J) (h : Dual K (V K)) : Read K J :=
  (LinearMap.single K (fun _ : J => K) j).comp h

theorem curl_probe (i : I) (u v : V K) (j : J) (h : Dual K (V K)) :
    T.curl i u v (probe j h) = T.c i j * (T.m (T.b j) u * h v - T.m (T.b j) v * h u) := by
  unfold curl
  simp only [LinearMap.coe_mk,AddHom.coe_mk]
  rw [Finset.sum_eq_single j]
  · simp [probe]
  · intro b _ ne; simp [probe,Pi.single_apply,ne]
  simp

def Active (i : I) (j : J) := T.c i j ≠ 0 ∧ T.m (T.b j) ≠ T.m i

theorem escape (h : T.m k ≠ T.m i) : ∃ u : V K, T.m i u = 0 ∧ T.m k u ≠ 0 := by
  by_contra! no
  apply h
  apply LinearMap.ext
  intro x
  have e := no (x - T.m i x • T.e) (by simp [T.unit])
  simpa [T.unit,sub_eq_zero] using e

end Table
end
end Length39.QuotientPencil

namespace Length39.QuotientPencil
open Matrix Module MMRank Projection44 Rank38 Square39 Moving39 Rank344 Five39 High39
open High39.Last High39.Growth High39.Planes High39.Tests Length39.Projected
noncomputable section
open scoped Classical
variable {K I J Y : Type*} [Field K] [Fintype J] [AddCommGroup Y] [Module K Y]

namespace Table
variable (T : Table K I J Y)
variable {i k : I} {j : J} {u v : V K}

theorem plane (i k : I) : 2 ≤ finrank K ((T.m i).ker ⊓ (T.m k).ker : Submodule K (V K)) := by
  have u := (T.m i).finrank_range_add_finrank_ker
  have v := (T.m k).finrank_range_add_finrank_ker
  have h := Submodule.finrank_sup_add_finrank_inf_eq (T.m i).ker (T.m k).ker
  have l := (T.m i).range.finrank_le
  have r := (T.m k).range.finrank_le
  have e := ((T.m i).ker ⊔ (T.m k).ker : Submodule K (V K)).finrank_le
  rw [finrank_self] at l r
  rw [show finrank K (V K) = 4 by simp [V]] at u v e
  omega

theorem detect (act : T.Active i j) (uz : T.m (T.b j) u ≠ 0)
    (vz : T.m (T.b j) v = 0) (all : ∀ h, T.curl i u v (probe j h) = 0) : v = 0 := by
  funext l
  have r := all (LinearMap.proj l)
  rw [T.curl_probe,vz,zero_mul,sub_zero] at r
  exact (mul_eq_zero.mp ((mul_eq_zero.mp r).resolve_left act.1)).resolve_left uz

variable [FiniteDimensional K Y]
theorem together {l : I} {j' : J} (hu : T.m i u = 0) (act : T.Active k j') :
    ∃ w ∈ ((T.m i).ker ⊓ (T.m l).ker : Submodule K (V K)), w ≠ 0 ∧
      ∃ p z, T.m k p = 0 ∧ T.m k z = 0 ∧ T.curl i u w = T.curl k p z := by
  obtain ⟨p,hp,pn⟩ := T.escape act.2
  let U := (T.m i).ker ⊓ (T.m l).ker
  let W := (T.m k).ker ⊓ (T.m (T.b j')).ker
  let F := ((T.curl i u).domRestrict U).coprod ((T.curl k p).domRestrict W)
  have sub : F.range ≤ T.holes := by
    rintro _ ⟨⟨x,y⟩,rfl⟩
    exact T.holes.add_mem (T.curl_mem hu x.property.1) (T.curl_mem hp y.property.1)
  have dim := F.finrank_range_add_finrank_ker
  rw [finrank_prod] at dim
  have hi := (Submodule.finrank_mono sub).trans T.budget
  have a : 2 ≤ finrank K U := T.plane _ _
  have b : 2 ≤ finrank K W := T.plane _ _
  obtain ⟨⟨w,z⟩,h,n⟩ := F.ker.ne_bot_iff.mp (Submodule.one_le_finrank_iff.mp (by omega))
  change T.curl i u w.val + T.curl k p z.val = 0 at h
  refine ⟨_,w.property,?_,p,-z.val,hp,by rw [map_neg,show T.m k z.val = 0 from z.property.1,neg_zero],?_⟩
  · intro e
    rw [e,map_zero,zero_add] at h
    have ze := T.detect act pn z.property.2 (fun g => by rw [h];rfl)
    exact n (Prod.ext (Subtype.ext e) (Subtype.ext ze))
  rw [map_neg]
  exact eq_neg_of_add_eq_zero_left h

end Table
end
end Length39.QuotientPencil

namespace Length39.QuotientPencil
open Matrix Module MMRank Projection44 Rank38 Square39 Moving39 Rank344 Five39 High39
open High39.Last High39.Growth High39.Planes High39.Tests Length39.Projected
noncomputable section
open scoped Classical
variable {K I J Y : Type*} [Field K] [Fintype J] [AddCommGroup Y] [Module K Y]

namespace Table
variable (T : Table K I J Y)
variable {i k : I} {j : J} {u v : V K}

variable [FiniteDimensional K Y]
theorem same {l : J} (h : T.Active i j) (act : T.Active k l) : T.Active k j := by
  obtain ⟨u,z,n⟩ := T.escape h.2
  obtain ⟨w,hw,wn,p,r,hp,hr,e⟩ := T.together (l:=T.b j) z act
  by_contra bad
  apply wn
  apply T.detect h n hw.2
  intro g
  rw [e,T.curl_probe]
  by_cases zero : T.c k j = 0
  · rw [zero,zero_mul]
  have eq : T.m (T.b j) = T.m k := by_contra (fun ne => bad ⟨zero,ne⟩)
  rw [eq,hp,hr,zero_mul,zero_mul,sub_self,mul_zero]

def Spanning : Prop :=
  ∀ x, (∀ j, (∃ i, T.Active i j) → T.m (T.b j) x = 0) → x = 0

theorem unique (full : T.Spanning) {l : J} (h : T.Active i j) (act : T.Active k l) :
    T.m k = T.m i := by
  by_contra ne
  obtain ⟨u,z,n⟩ := T.escape ne
  obtain ⟨w,hw,wn,p,r,hp,hr,e⟩ := T.together (l:=k) z act
  apply wn
  apply full
  rintro q ⟨a,ha⟩
  have nz := (T.same ha h).1
  have eq := DFunLike.congr_fun e (probe q (T.m k))
  rw [T.curl_probe,T.curl_probe,hp,hr,show T.m k w = 0 from hw.2,
    mul_zero,mul_zero,mul_zero,sub_self,mul_zero,zero_sub,mul_neg,neg_eq_zero] at eq
  exact (mul_eq_zero.mp ((mul_eq_zero.mp eq).resolve_left nz)).resolve_right n

end Table
end
end Length39.QuotientPencil

namespace Length39.QuotientPencil
open Matrix Module MMRank Projection44 Rank38 Square39 Moving39 Rank344 Five39 High39
open High39.Last High39.Growth High39.Planes High39.Tests Length39.Projected
noncomputable section
open scoped Classical
variable {K I J Y : Type*} [Field K] [Fintype J] [AddCommGroup Y] [Module K Y]
variable [Fintype I] {a : Square K I} {η f s u v : V K} {S : Set (V K)}

abbrev rows (s : V K) := matricesInto (S:=Fin 4) (coordinateHyperplane s)
abbrev tests (a : Square K I) (s : V K) := (rows s).map a.toCoefficients.gamma
abbrev code (a : Square K I) (η s : V K) := Rank344.M a η * tests a s
abbrev testAt (a : Square K I) (s : V K) (i : I) : Dual K (tests a s) :=
  (LinearMap.proj i).comp (tests a s).subtype
abbrev pt (a : Square K I) (η : V K) (i : I) : Dual K (V K) :=
  (LinearMap.proj i).comp (words a η)

theorem points (X : Submodule K (I → K)) :
    ∃ (n : ℕ) (b : Fin n → I) (c : I → Fin n → K), n = finrank K X ∧
      (∀ i x, x ∈ X → x i = ∑ j, c i j * x (b j)) ∧
      ∀ j, (fun i => c i j) ∈ X := by
  let T := X.subtype
  let t : I → Dual K X := fun i => (LinearMap.proj i).comp T
  obtain ⟨ι,a,ai,span,li⟩ := exists_linearIndependent' K t
  let _ := Fintype.ofInjective a ai
  let U : X →ₗ[K] ι → K := LinearMap.pi (t ∘ a)
  have ui : Function.Injective U := by
    apply (injective_iff_map_eq_zero _).mpr
    intro x zero
    let F : Dual K X →ₗ[K] K := LinearMap.applyₗ x
    have le : Submodule.span K (Set.range (t ∘ a)) ≤ F.ker := by
      apply Submodule.span_le.mpr
      rintro _ ⟨i,rfl⟩
      exact congrFun zero i
    rw [span] at le
    apply X.subtype_injective
    rw [map_zero]
    funext i
    exact le (Submodule.subset_span (Set.mem_range_self i))
  have hi := LinearMap.finrank_le_finrank_of_injective ui
  have low := li.fintype_card_le_finrank
  rw [Module.finrank_fintype_fun_eq_card] at hi
  rw [Subspace.dual_finrank_eq] at low
  let n := finrank K X
  let E := Fintype.equivFinOfCardEq (le_antisymm low hi)
  let b : Fin n → I := a ∘ E.symm
  let W : X →ₗ[K] Fin n → K := LinearMap.pi (t ∘ b)
  have inj : Function.Injective W := by
    intro x y e
    apply ui
    funext j
    obtain ⟨k,rfl⟩ := E.symm.surjective j
    exact congrFun e k
  let L := LinearEquiv.ofBijective W ⟨inj,(LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (by rw [Module.finrank_fintype_fun_eq_card,Fintype.card_fin])).mp inj⟩
  refine ⟨n,b,(fun i j => (L.symm (Pi.single j 1)).val i),rfl,?_,fun j => (L.symm _).property⟩
  intro i x hx
  let z : X := ⟨x,hx⟩
  have eq : ∑ j : Fin n, x (b j) • (Pi.single j 1 : Fin n → K) = L z := by
    funext j
    simp [Finset.sum_apply,Pi.single_apply]
    rfl
  have h := congrArg (fun v => L.symm v) eq
  simp only [map_sum,map_smul,LinearEquiv.symm_apply_apply] at h
  have d := congrArg (fun y : X => y.val i) h.symm
  simpa [Finset.sum_apply,Submodule.coe_sum,smul_eq_mul,mul_comm] using d

end
end Length39.QuotientPencil

namespace Length39.QuotientPencil
open Matrix Module MMRank Projection44 Rank38 Square39 Moving39 Rank344 Five39 High39
open High39.Last High39.Growth High39.Planes High39.Tests Length39.Projected
noncomputable section
open scoped Classical
variable {K I J : Type*} [Field K] [Fintype J]
variable [Fintype I] {a : Square K I} {η f s u v : V K} {S : Set (V K)}

def NoWord (a : Square K I) (η s : V K) : Prop :=
  ∀ d : Rank344.D a η, (∀ u, Cubic.matrix a η d u *ᵥ s = 0) → d = 0

theorem test_dim (a : Square K I) (sn : s ≠ 0) : finrank K (tests a s) = 12 := by
  have inj : Function.Injective (a.toCoefficients.gamma.domRestrict (rows s)) :=
    fun _ _ e => Subtype.ext (a.gamma_injective e)
  unfold tests rows
  rw [← LinearMap.range_domRestrict,LinearMap.finrank_range_of_inj inj,rows,
    finrank_matricesInto,Fintype.card_fin]
  have := hyper_dim s sn
  omega

theorem free (hn : η ≠ 0) (n : NoWord a η s) (e : V K)
    (F : V K →ₗ[K] tests a s)
    (h : ∀ i x, testAt a s i (F x) = pt a η i x * testAt a s i (F e)) : F = 0 := by
  have eq (v : V K) : (F v).val = words a η v * (F e).val := funext (fun i => h i v)
  have mem : (F e).val ∈ Rank344.D a η := by
    apply mem_conductor.mpr
    rintro _ ⟨A,hA,rfl⟩
    obtain ⟨v,hv⟩ := hyperplaneInput_surjective η hn ⟨A,hA⟩
    rw [← show (hyperplaneInput η v).val = A from congrArg Subtype.val hv]
    change words a η v * (F e).val ∈ _
    rw [← eq]
    obtain ⟨C,_,hC⟩ := (F v).property
    exact ⟨C,hC⟩
  have zero : (⟨(F e).val,mem⟩ : Rank344.D a η) = 0 := by
    apply n
    intro v
    obtain ⟨C,hC,r⟩ := (F v).property
    have ec : Cubic.matrix a η ⟨(F e).val,mem⟩ v = C := by
      apply a.gamma_injective
      rw [Cubic.evaluate,r,eq v]
    rw [ec]
    funext i
    have z := (mem_matricesInto _ _).mp hC (show (Pi.single i 1 : V K) ᵥ* C ∈
      C.vecMulLinear.range from ⟨_,rfl⟩)
    change s ⬝ᵥ ((Pi.single i 1 : V K) ᵥ* C) = 0 at z
    rw [dotProduct_comm,← dotProduct_mulVec,single_dotProduct,one_mul] at z
    exact z
  apply LinearMap.ext
  intro v
  apply Subtype.ext
  rw [eq,show (F e).val = 0 from congrArg Subtype.val zero,mul_zero]
  rfl

theorem make (p : Prepared a η) (sn : s ≠ 0) (n : NoWord a η s)
    (hi : finrank K (code a η s) ≤ 17) :
    ∃ k, ∃ T : Table K I (Fin k) (tests a s), T.m = pt a η ∧ T.y = testAt a s ∧
      ∀ j, (fun i => T.c i j) ∈ code a η s := by
  obtain ⟨k,b,c,sz,r,h⟩ := points (code a η s)
  obtain ⟨e,he⟩ := unit_row p
  refine ⟨k,⟨pt a η,testAt a s,b,c,e,fun i => congrFun he i,?_,free p.hη n e,?_,test_dim _ sn⟩,rfl,rfl,h⟩
  · intro i x z
    exact r _ _ (Submodule.mul_mem_mul (words_mem a η x) z.property)
  rw [Fintype.card_fin,sz]
  exact hi

end
end Length39.QuotientPencil

namespace Length39.QuotientPencil
open Matrix Module MMRank Projection44 Rank38 Square39 Moving39 Rank344 Five39 High39
open High39.Last High39.Growth High39.Planes High39.Tests Length39.Projected
noncomputable section
open scoped Classical
variable {K I J : Type*} [Field K] [Fintype J]
variable [Fintype I] {a : Square K I} {η f s u v : V K} {S : Set (V K)}

theorem pairing (p : Prepared a η) {x : I → K} (hx : x ∈ B0 a η)
    {w : I → K} (hw : w ∈ code a η s) : x ⬝ᵥ w = 0 := by
  have sub : code a η s ≤ (dotProductBilin K K x).ker := by
    apply Submodule.mul_le.mpr
    rintro _ ⟨A,hA,rfl⟩ _ ⟨C,_,rfl⟩
    obtain ⟨v,hv⟩ := hyperplaneInput_surjective η p.hη ⟨A,hA⟩
    rw [← show (hyperplaneInput η v).val = A from congrArg Subtype.val hv]
    change x ⬝ᵥ (words a η v * a.toCoefficients.gamma C) = 0
    rw [WideFour.dot_test,quiet_iff.mp (base_quiet p hx) v,Matrix.mul_zero,trace_zero]
  exact sub hw

theorem pt_eq (i k : I) : pt a η i = pt a η k ↔ pts a η i = pts a η k := by
  constructor
  · intro h
    funext j
    have e : words a η (Pi.single j 1) i = words a η (Pi.single j 1) k :=
      DFunLike.congr_fun h _
    simpa only [words_apply,single_dotProduct,one_mul] using e
  intro h
  apply LinearMap.ext
  intro v
  change words a η v i = words a η v k
  rw [words_apply,words_apply,h]

theorem group_size [Infinite K] (B : WideFour.Box a η S) (i : I) :
    {k | pt a η k = pt a η i}.ncard ≤ 3 := by
  apply Four.small_class B.rect B.data (G:={k | pt a η k = pt a η i}) i (show pt a η i = _ from rfl)
  intro k hk u
  exact DFunLike.congr_fun (show pt a η k = pt a η i from hk).symm u

theorem silent_group [Infinite K] (B : WideFour.Box a η S) (i : I)
    (w : I → K) (mem : w ∈ code a η s)
    (group : ∀ k, w k ≠ 0 → pt a η k = pt a η i)
    (A : M4 K) : a.toCoefficients.beta A ⬝ᵥ w = 0 := by
  let G := {k | pt a η k = pt a η i}
  obtain ⟨x,hx,e⟩ := project_beta B.data.triples le_rfl G (Or.inr (group_size B i)) A
  refine Eq.trans ?_ (pairing B.data.win.prep hx mem)
  apply Finset.sum_congr rfl
  intro k _
  by_cases z : w k = 0
  · simp [z]
  have h : k ∈ G := group k z
  have eq : x k = a.toCoefficients.beta A k := by simpa [h] using congrFun e k
  rw [eq]

theorem rank_one (p x : V K) (h : s ⬝ᵥ x = 0) : vecMulVec p x ∈ rows s := by
  apply (mem_matricesInto _ _).mpr
  rintro _ ⟨z,rfl⟩
  rw [vecMulLinear_apply,vecMul_vecMulVec]
  exact Submodule.smul_mem _ _ h

theorem beta_mem (A : M4 K) (h : A *ᵥ η = 0) : a.toCoefficients.beta A ∈ B0 a η := by
  refine ⟨A,(mem_matricesInto _ _).mpr ?_,rfl⟩
  rintro _ ⟨z,rfl⟩
  change η ⬝ᵥ (z ᵥ* A) = 0
  rw [dotProduct_comm,← dotProduct_mulVec,h,dotProduct_zero]

end
end Length39.QuotientPencil

namespace Length39.QuotientPencil
open Matrix Module MMRank Projection44 Rank38 Square39 Moving39 Rank344 Five39 High39
open High39.Last High39.Growth High39.Planes High39.Tests Length39.Projected
noncomputable section
open scoped Classical
variable {K I J : Type*} [Field K] [Fintype J]
variable [Fintype I] {a : Square K I} {η f s u v : V K} {S : Set (V K)}

variable [Infinite K] (T : Table K I J (tests a s))
  (em : T.m = pt a η) (ey : T.y = testAt a s)
  (inCode : ∀ j, (fun i => T.c i j) ∈ code a η s)

omit [Fintype J] [Infinite K] in
theorem seen (sn : s ≠ 0) (hn : η ≠ 0) (vn : v ≠ 0) :
    ∃ (z : tests a s) (A : M4 K), a.toCoefficients.beta A ⬝ᵥ (words a η v * z.val) = 1 := by
  have nz : coordinateHyperplane s ≠ ⊥ := by
    intro h
    have e := hyper_dim _ sn
    rw [h,finrank_bot] at e
    omega
  obtain ⟨x,hx,xn⟩ := (Submodule.ne_bot_iff _).mp nz
  obtain ⟨t,ht⟩ := exists_dotProduct_eq_one _ xn
  obtain ⟨r,hr⟩ := exists_dotProduct_eq_one _ hn
  obtain ⟨p,hp⟩ := exists_dotProduct_eq_one _ vn
  let C := vecMulVec p x
  let A := vecMulVec t r
  refine ⟨⟨_,⟨C,rank_one p x hx,rfl⟩⟩, A, ?_⟩
  rw [WideFour.dot_test]
  change trace (C * gammaOut a (a.toCoefficients.alpha (vecMulVec η v) * a.toCoefficients.beta A)) = 1
  unfold C A
  rw [gammaOut_mul,mul_vecMulVec,vecMulVec_mulVec,hr,op_smul_eq_smul,one_smul,
    mul_vecMulVec,vecMulVec_mulVec,dotProduct_comm x t,ht,op_smul_eq_smul,one_smul,trace_vecMulVec,hp]

omit [Infinite K] in
include em ey in
theorem interpolate (v : V K) (z : tests a s) :
    words a η v * z.val =
      ∑ j, (T.m (T.b j) v * T.y (T.b j) z) • (fun i => T.c i j) := by
  funext i
  rw [Finset.sum_apply]
  have h := T.row i v z
  rw [em,ey] at h
  rw [em,ey]
  exact h.trans (Finset.sum_congr rfl (fun _ _ => mul_comm _ _))

include em ey inCode in
theorem spanning (B : WideFour.Box a η S) (sn : s ≠ 0) : T.Spanning := by
  intro x vanish
  by_contra xn
  obtain ⟨z,A,h⟩ := seen (a:=a) sn B.data.win.prep.hη xn
  rw [interpolate T em ey,dotProduct_sum] at h
  apply (zero_ne_one : (0 : K) ≠ 1)
  refine Eq.trans ?_ h
  symm
  apply Finset.sum_eq_zero
  intro j _
  rw [dotProduct_smul]
  by_cases act : ∃ i, T.Active i j
  · rw [vanish _ act,zero_mul,zero_smul]
  have sup (i : I) (nz : T.c i j ≠ 0) : pt a η i = pt a η (T.b j) := by
    rw [← em]
    exact (not_not.mp (fun n => act ⟨i,nz,n⟩)).symm
  rw [silent_group B (T.b j) _ (inCode j) sup A,smul_zero]

end
end Length39.QuotientPencil

namespace Length39.QuotientPencil
open Matrix Module MMRank Projection44 Rank38 Square39 Moving39 Rank344 Five39 High39
open High39.Last High39.Growth High39.Planes High39.Tests Length39.Projected
noncomputable section
open scoped Classical
variable {K I J : Type*} [Field K] [Fintype J]
variable [Fintype I] {a : Square K I} {η f s u v : V K} {S : Set (V K)}

variable [Infinite K] (T : Table K I J (tests a s))
  (em : T.m = pt a η) (ey : T.y = testAt a s)
  (inCode : ∀ j, (fun i => T.c i j) ∈ code a η s)

include em ey inCode
theorem exceptional (B : WideFour.Box a η S) (sn : s ≠ 0) :
    ∃ G : Set I, G.ncard ≤ 3 ∧
      ∀ i, i ∉ G → ∀ j, T.c i j ≠ 0 → pts a η (T.b j) = pts a η i := by
  have full := spanning T em ey inCode B sn
  obtain ⟨j,i,h⟩ : ∃ j i, T.Active i j := by
    by_contra! bad
    have e := full T.e (by rintro j ⟨i,h⟩;exact (bad j i h).elim)
    obtain ⟨i⟩ := Fintype.card_pos_iff.mp (show 0 < Fintype.card I by rw [B.data.size];decide)
    have one := T.unit i
    rw [e,map_zero] at one
    exact zero_ne_one one
  refine ⟨_,group_size B i,?_⟩
  intro k out l nz
  rw [← pt_eq,← em]
  by_contra ne
  have eq := T.unique full h (show T.Active k l from ⟨nz,ne⟩)
  rw [em] at eq
  exact out eq

theorem isolate {G : Set I}
    (rest : ∀ i, i ∉ G → ∀ j, T.c i j ≠ 0 → pts a η (T.b j) = pts a η i)
    (i : I) (z : tests a s) :
    ∃ w ∈ code a η s, ∀ k, k ∉ G →
      w k = if pts a η k = pts a η i then z.val k else 0 := by
  let g := fun j => if pts a η (T.b j) = pts a η i then z.val (T.b j) else 0
  refine ⟨∑ j, g j • (fun l => T.c l j), Submodule.sum_mem _
    (fun j _ => Submodule.smul_mem _ _ (inCode j)), ?_⟩
  intro k hk
  have e := T.row k T.e z
  simp only [T.unit,one_mul,ey] at e
  change z.val k = ∑ j, T.c k j * z.val (T.b j) at e
  rw [Finset.sum_apply]
  split <;> rename_i he
  · rw [e]
    apply Finset.sum_congr rfl
    intro j _
    rw [Pi.smul_apply,smul_eq_mul,mul_comm]
    by_cases nz : T.c k j = 0
    · rw [nz,zero_mul,zero_mul]
    simp only [g,rest k hk j nz,he,ite_true]
  apply Finset.sum_eq_zero
  intro j _
  by_cases nz : T.c k j = 0
  · simp [nz]
  simp [g,rest k hk j nz,he]

end
end Length39.QuotientPencil

namespace Length39.QuotientPencil
open Matrix Module MMRank Projection44 Rank38 Square39 Moving39 Rank344 Five39 High39
open High39.Last High39.Growth High39.Planes High39.Tests Length39.Projected
noncomputable section
open scoped Classical
variable {K I J : Type*} [Field K] [Fintype J]
variable [Fintype I] {a : Square K I} {η f s u v : V K} {S : Set (V K)}

theorem quiet_classes [Infinite K] (B : WideFour.Box a η S) (sn : s ≠ 0)
    (n : NoWord a η s) (hi : finrank K (code a η s) ≤ 17) :
    ∃ G : Set I, G.ncard ≤ 3 ∧ ∀ i : I, ∀ A : M4 K, A *ᵥ η = 0 →
      (∀ j ∈ G, a.toCoefficients.beta A j = 0) → ∀ x : V K, s ⬝ᵥ x = 0 →
        x ᵥ* (∑ j : {j : I // pts a η j = pts a η i},
          a.toCoefficients.beta A j.val • a.W j.val) = 0 := by
  obtain ⟨_,T,em,ey,inc⟩ := make B.data.win.prep sn n hi
  obtain ⟨G,sz,rest⟩ := exceptional T em ey inc B sn
  refine ⟨G,sz,?_⟩
  intro i A hA van x hx
  funext r
  let p : V K := Pi.single r 1
  let z : tests a s := ⟨_,⟨_,rank_one p x hx,rfl⟩⟩
  obtain ⟨w,hw,eq⟩ := isolate T em ey inc rest i z
  have kill := pairing B.data.win.prep (beta_mem A hA) hw
  let P := fun j => pts a η j = pts a η i
  unfold dotProduct at kill
  rw [← Fintype.sum_subtype_add_sum_subtype P] at kill
  have off : ∑ j : {k // ¬ P k}, a.toCoefficients.beta A j.val * w j.val = 0 := by
    apply Finset.sum_eq_zero
    intro j _
    by_cases h : j.val ∈ G
    · rw [van _ h,zero_mul]
    rw [eq _ h,ite_eq_right j.property,mul_zero]
  rw [off,add_zero] at kill
  rw [vecMul_sum,Finset.sum_apply]
  refine Eq.trans ?_ kill
  apply Finset.sum_congr rfl
  intro j _
  rw [vecMul_smul,Pi.smul_apply,smul_eq_mul]
  by_cases h : j.val ∈ G
  · rw [van _ h,zero_mul,zero_mul]
  rw [eq _ h,ite_eq_left j.property]
  congr 1
  change (x ᵥ* a.W j.val) r = trace (a.W j.val * vecMulVec p x)
  rw [mul_vecMulVec,trace_vecMulVec,dotProduct_comm,dotProduct_mulVec]
  simp [p]

end
end Length39.QuotientPencil

namespace Length39
open Matrix Module MMRank Projection44 Rank38 Square39 Moving39 Rank344 Five39 High39
open High39.Last High39.Growth QuotientPencil
noncomputable section
variable {K I : Type*} [Field K] [Fintype I] {a : Square K I} {η : V K} {S : Set (V K)}

theorem no_quotient_pencil [IsAlgClosed K] [CharZero K] (B : WideFour.Box a η S) (s : V K)
    (sn : s ≠ 0) (H : Submodule K (V K)) (dh : finrank K H = 2)
    (sub : ∀ x ∈ H, tensor x s ∈ fullMaps a η) : False := by
  have n : NoWord a η s := no_full_word B s sn H dh sub (no_fixed_row B)
  obtain ⟨G,small,quiet⟩ := quiet_classes B sn n (seventeen B s sn H dh sub)
  exact class_cross B.rect B.data.win.prep B.data.size sn G small quiet

end
end Length39
#print axioms Length39.no_quotient_pencil
