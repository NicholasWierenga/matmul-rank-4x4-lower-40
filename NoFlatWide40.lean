module

public import FourWide26

@[expose] public section

/-! Punctured support bounds. Project a rank-one test onto
the quotient by the first labels already accounted for. -/
namespace Length39.WideFour
open Matrix Module MMRank Projection44 Rank38 Square39 Moving39 Rank344 Five39 High39
open High39.Last High39.Growth High39.Planes High39.Tests Length39.Projected Length39.Joint SixRow
noncomputable section
open scoped Classical
variable {K I : Type*} [Field K] [Fintype I]
variable {a : Square K I} {η : V K} {S : Set (V K)} {n : ℕ}
variable {f g r s b : V K}


variable {G J : Set I} {p b : V K}

def pick (a : Square K I) (G : Set I) : M4 K →ₗ[K] G → K :=
  LinearMap.pi fun i => (LinearMap.proj i.val).comp a.toCoefficients.beta

abbrev thrown (a : Square K I) (J : Set I) (p : V K) :=
  (labelsGroup a J).comap (vecMulVecBilin K K p)

theorem synthesis (C B : M4 K)
    (supp : ∀ i ∉ G ∪ J, a.toCoefficients.gamma C i = 0)
    (kill : B ∈ (pick a G).ker) : C * B ∈ labelsGroup a J := by
  rw [a.rotate.exact_formula]
  apply Submodule.sum_mem
  intro i _
  by_cases h : i ∈ J
  · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i,h,rfl⟩)
  change (a.toCoefficients.beta B i * a.toCoefficients.gamma C i) • a.U i ∈ _
  by_cases hg : i ∈ G
  · have e : a.toCoefficients.beta B i = 0 := congrFun (LinearMap.mem_ker.mp kill) ⟨i,hg⟩
    rw [e,zero_mul,zero_smul]
    exact Submodule.zero_mem _
  rw [supp _ (not_or.mpr ⟨hg,h⟩),mul_zero,zero_smul]
  exact Submodule.zero_mem _

theorem row_cap [Infinite K] (A : Data a η S n) (rect : RectBound K 3 33)
    (bn : b ≠ 0) (all : ∀ B : M4 K, b ᵥ* B = 0 → B ∈ (pick a G).ker) : G.ncard ≤ 2 := by
  apply row_two a rect A.win.prep.hn A.size.le G _ (finrank_span_singleton bn)
  intro i hi
  apply (mem_matricesInto _ _).mpr
  rintro _ ⟨x,rfl⟩
  by_contra bad
  obtain ⟨y,ne,van⟩ := separate_row _ _ bad
  have by0 := van _ (Submodule.mem_span_singleton_self _)
  have e : trace (a.V i * vecMulVec y x) = 0 :=
    congrFun (LinearMap.mem_ker.mp (all _ (by rw [vecMul_vecMulVec,by0,zero_smul]))) ⟨i,hi⟩
  rw [mul_vecMulVec,trace_vecMulVec,dotProduct_comm,dotProduct_mulVec] at e
  exact ne e

theorem outside_cost [Infinite K] (A : Data a η S n) (rect : RectBound K 3 33)
    (bn : b ≠ 0) (supp : ∀ i ∉ G ∪ J, a.toCoefficients.gamma (vecMulVec p b) i = 0)
    (small : finrank K (thrown a J p) ≤ 1) :
    5 ≤ G.ncard + finrank K (thrown a J p) := by
  let D := thrown a J p
  let Y : M4 K →ₗ[K] V K := (vecMulBilin K K b)
  let Q := D.mkQ.comp Y
  have sur : Function.Surjective Q := by
    intro y
    obtain ⟨x,rfl⟩ := D.mkQ_surjective y
    obtain ⟨u,hu⟩ := exists_dotProduct_eq_one _ bn
    refine ⟨vecMulVec u x,?_⟩
    change D.mkQ (b ᵥ* vecMulVec u x) = D.mkQ x
    rw [vecMul_vecMulVec,dotProduct_comm,hu,one_smul]
  have le : (pick a G).ker ≤ Q.ker := by
    intro B hB
    apply LinearMap.mem_ker.mpr
    apply (Submodule.Quotient.mk_eq_zero D).mpr
    change vecMulVec p (b ᵥ* B) ∈ labelsGroup a J
    rw [← vecMulVec_mul]
    exact synthesis _ _ supp hB
  have eq := Q.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr sur,finrank_top,Submodule.finrank_quotient,
    show finrank K (V K) = 4 by simp [V]] at eq
  have d := (pick a G).finrank_range_add_finrank_ker
  have h := (pick a G).range.finrank_le
  rw [Module.finrank_fintype_fun_eq_card,Set.fintypeCard_eq_ncard] at h
  have k := Submodule.finrank_mono le
  change finrank K D ≤ 1 at small
  change 5 ≤ G.ncard + finrank K D
  by_contra! lo
  have same := Submodule.eq_of_le_of_finrank_le le (by omega)
  have low : G.ncard ≤ 2 := by
    apply row_cap A rect bn
    intro B z
    apply same.ge
    rw [LinearMap.mem_ker,LinearMap.comp_apply,show Y B = 0 from z,map_zero]
  omega

end
end Length39.WideFour

#print axioms Length39.WideFour.outside_cost

/-! Every nonzero simple test needs six labels. If one punctured
class has a different evaluated direction, five other labels remain. -/
namespace Length39.WideFour
open Matrix Module MMRank Projection44 Rank38 Square39 Moving39 Rank344 Five39 High39
open High39.Last High39.Growth High39.Planes High39.Tests Length39.Projected Length39.Joint SixRow
noncomputable section
open scoped Classical
variable {K I : Type*} [Field K] [Fintype I]
variable {a : Square K I} {η : V K} {S : Set (V K)} {n : ℕ}
variable {f g r s b : V K}


variable {G J : Set I} {p b : V K}

theorem thrown_zero
    (sep : ∀ y : V K, vecMulVec p y ∈ labelsGroup a J → y = 0) :
    finrank K (thrown a J p) = 0 := by
  rw [Submodule.finrank_eq_zero]
  exact eq_bot_iff.mpr sep

theorem thrown_empty (a : Square K I) (pn : p ≠ 0) :
    finrank K (thrown a ∅ p) = 0 := by
  apply thrown_zero
  intro y hy
  rw [labelsGroup,Set.image_empty,Submodule.span_empty,Submodule.mem_bot] at hy
  exact ((outerProduct_eq_zero_iff _ _).mp hy).resolve_left pn

theorem outer_column (p y : V K) : (vecMulVec p y).transpose ∈ matricesInto (S:=Fin 4)
    (Submodule.span K {p}) := by
  apply (mem_matricesInto _ _).mpr
  rintro _ ⟨x,rfl⟩
  rw [vecMulLinear_apply,vecMul_transpose,vecMulVec_mulVec,op_smul_eq_smul]
  exact Submodule.mem_span_singleton.mpr ⟨_,rfl⟩

theorem thrown_line (pn : p ≠ 0) (X : M4 K) (eq : ∀ i ∈ J, a.U i = X)
    (out : X.transpose ∉ matricesInto (S:=Fin 4) (Submodule.span K {p})) :
    finrank K (thrown a J p) = 0 := by
  have le : labelsGroup a J ≤ Submodule.span K {X} := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i,hi,rfl⟩
    rw [eq i hi]
    exact Submodule.mem_span_singleton_self _
  apply thrown_zero
  intro y hy
  obtain ⟨c,e⟩ := Submodule.mem_span_singleton.mp (le hy)
  by_cases cn : c = 0
  · rw [cn,zero_smul] at e
    exact ((outerProduct_eq_zero_iff _ _).mp e.symm).resolve_left pn
  apply False.elim
  apply out
  apply (Submodule.smul_mem_iff _ cn).mp
  rw [← transpose_smul,e]
  exact outer_column _ _

theorem simple_six [Infinite K] (A : Data a η S n) (rect : RectBound K 3 33)
    (pn : p ≠ 0) (bn : b ≠ 0)
    (supp : ∀ i ∉ G, a.toCoefficients.gamma (vecMulVec p b) i = 0) :
    6 ≤ G.ncard := by
  by_cases all : ∀ i ∈ G, (a.U i).transpose ∈ matricesInto (S:=Fin 4) (Submodule.span K {p})
  · have l := line_two a rect A.win.prep.hn A.size.le G _ (finrank_span_singleton pn) all
    have c := outside_cost (G:=G) A rect bn (J:=∅)
      (fun i h => supp i (fun e => h (Or.inl e))) ((thrown_empty a pn).le.trans (by decide))
    rw [thrown_empty a pn] at c
    omega
  push Not at all
  obtain ⟨i,hi,out⟩ := all
  have d := thrown_line (a:=a) (J:={i}) pn _ (by rintro _ rfl;rfl) out
  have cap := outside_cost (G:=G \ {i}) A rect bn
    (fun j h => supp j (fun e => h (by
      by_cases k : j = i
      · exact Or.inr k
      exact Or.inl ⟨e,k⟩))) (d.le.trans (by decide))
  rw [d,add_zero] at cap
  have lg := Set.ncard_sdiff_add_ncard_of_subset (Set.singleton_subset_iff.mpr hi)
  rw [Set.ncard_singleton] at lg
  omega

end
end Length39.WideFour

#print axioms Length39.WideFour.simple_six

/-! A test on at most seven labels is simple. If at most four
labels remain outside a fixed multiplier class, the test shares
the class's column line. -/
namespace Length39.WideFour
open Matrix Module MMRank Projection44 Rank38 Square39 Moving39 Rank344 Five39 High39
open High39.Last High39.Growth High39.Planes High39.Tests Length39.Projected Length39.Joint SixRow
noncomputable section
open scoped Classical
variable {K I : Type*} [Field K] [Fintype I]
variable {a : Square K I} {η : V K} {S : Set (V K)} {n : ℕ}
variable {f g r s b : V K}


variable {G J : Set I} {p b : V K} {C : M4 K}

theorem short (small : G.ncard ≤ 7) (nz : C ≠ 0)
    (supp : ∀ i ∉ G, a.toCoefficients.gamma C i = 0) :
    ∃ p b : V K, p ≠ 0 ∧ b ≠ 0 ∧ C = vecMulVec p b := by
  let F := groupCore a G
  have cols (x : V K) : C *ᵥ x ∈ F := by
    intro y
    rw [← Matrix.mul_vecMulVec]
    exact a.mul_mem_span_of_gamma_supported G _ supp _
  have dim : finrank K F ≤ 1 := by
    have le := Submodule.finrank_mono
      (matricesColumns_le_of_le_core (Submodule.span K (a.U '' G)) F
        (show F ≤ matrixColumnCore _ from le_rfl))
    rw [LinearEquiv.finrank_map_eq,finrank_matricesInto,Fintype.card_fin] at le
    have hi := a.finrank_span_coefficients_le_ncard G
    omega
  have ex : ∃ x : V K, C *ᵥ x ≠ 0 := by
    by_contra! no
    exact nz (Matrix.ext_of_mulVec_single (fun i => by rw [no,zero_mulVec]))
  obtain ⟨x,xn⟩ := ex
  let p := C *ᵥ x
  have eq := Submodule.eq_of_le_of_finrank_le
    ((Submodule.span_singleton_le_iff_mem _ _).mpr (cols x)) (dim.trans_eq (finrank_span_singleton xn).symm)
  obtain ⟨y,hy⟩ := exists_dotProduct_eq_one _ xn
  have val : C = vecMulVec p (y ᵥ* C) := by
    apply Matrix.ext_of_mulVec_single
    intro j
    obtain ⟨c,hc⟩ := Submodule.mem_span_singleton.mp (eq.ge (cols (Pi.single j 1)))
    rw [vecMulVec_mulVec,op_smul_eq_smul,← dotProduct_mulVec,← hc,dotProduct_smul,
      hy,smul_eq_mul,mul_one]
  refine ⟨p,_,xn,?_,val⟩
  exact fun e => nz (val.trans (by rw [e,vecMulVec_zero]))

theorem test_six [Infinite K] (A : Data a η S n) (rect : RectBound K 3 33)
    (nz : C ≠ 0) (supp : ∀ i ∉ G, a.toCoefficients.gamma C i = 0) : 6 ≤ G.ncard := by
  by_contra! small
  obtain ⟨p,b,pn,bn,rfl⟩ := short (by omega) nz supp
  exact Nat.not_le_of_lt small (simple_six A rect pn bn supp)

theorem thrown_le (pn : p ≠ 0) (eq : ∀ i ∈ J, a.U i = C) :
    finrank K (thrown a J p) ≤ 1 := by
  let T : V K →ₗ[K] M4 K := vecMulVecBilin K K p
  have inj : Function.Injective T := (injective_iff_map_eq_zero T).mpr
    (fun y h => ((outerProduct_eq_zero_iff _ _).mp h).resolve_left pn)
  have le : (thrown a J p).map T ≤ labelsGroup a J := Submodule.map_comap_le _ _
  have sub : labelsGroup a J ≤ Submodule.span K {C} := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i,hi,rfl⟩
    rw [eq i hi]
    exact Submodule.mem_span_singleton_self _
  rw [(Submodule.equivMapOfInjective _ inj _).finrank_eq]
  apply (Submodule.finrank_mono (le.trans sub)).trans
  by_cases nz : C = 0
  · rw [nz,Submodule.span_zero_singleton,finrank_bot];decide
  exact (finrank_span_singleton nz).le

theorem throw_out (prep : Prepared a η) (cl : High39.Last.Class a η J)
    (i : I) (hi : i ∈ J) (pn : p ≠ 0) (out : p ∉ Submodule.span K {pts a η i}) :
    finrank K (thrown a J p) = 0 := by
  let L := Submodule.span K {pts a η i}
  have mn := pts_nonzero prep i
  by_cases eq : ∀ j ∈ J, a.U j = a.U i
  · apply thrown_line pn _ eq
    intro h
    have mem : pts a η i ∈ Submodule.span K {p} := (mem_matricesInto _ _).mp h
      ⟨η,by rw [vecMulLinear_apply,vecMul_transpose]⟩
    have e := Submodule.eq_of_le_of_finrank_le
      ((Submodule.span_singleton_le_iff_mem _ _).mpr mem)
      (by rw [finrank_span_singleton pn,finrank_span_singleton mn])
    exact out (e.ge (Submodule.mem_span_singleton_self _))
  push Not at eq
  obtain ⟨j,hj,ne⟩ := eq
  have aligned (k) (hk : k ∈ J) (diff : a.U k ≠ a.U i) :
      (a.U k).transpose ∈ matricesInto (S:=Fin 4) L ∧
      (a.U i).transpose ∈ matricesInto (S:=Fin 4) L := by
    have h := cl.columns hk hi
    have dep := prep.hdir k i (by
      intro r s
      rw [show a.U k *ᵥ η = a.U i *ᵥ η from h,mul_comm])
    exact common_columns _ _ η _ mn h rfl diff dep
  have all (k) (hk : k ∈ J) : (a.U k).transpose ∈ matricesInto (S:=Fin 4) L := by
    by_cases diff : a.U k = a.U i
    · rw [diff];exact (aligned j hj ne).2
    exact (aligned k hk diff).1
  apply thrown_zero
  intro y hy
  by_contra yn
  obtain ⟨z,hz⟩ := exists_dotProduct_eq_one _ yn
  have sub : labelsGroup a J ≤ L.comap ((mulVecBilin K K).flip z) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨k,hk,rfl⟩
    exact (mem_matricesInto _ _).mp (all _ hk) ⟨z,by rw [vecMulLinear_apply,vecMul_transpose];rfl⟩
  have val : vecMulVec p y *ᵥ z ∈ L := sub hy
  rw [vecMulVec_mulVec,dotProduct_comm,hz,op_smul_eq_smul,one_smul] at val
  exact out val

theorem packet [Infinite K] (A : Data a η S n) (rect : RectBound K 3 33)
    (cl : High39.Last.Class a η J) (i : I) (hi : i ∈ J)
    (nz : C ≠ 0) (supp : ∀ i ∉ G ∪ J, a.toCoefficients.gamma C i = 0)
    (low : G.ncard ≤ 4) :
    G.ncard = 4 ∧ 2 ≤ J.ncard ∧
      C.transpose ∈ matricesInto (S:=Fin 4) (Submodule.span K {pts a η i}) := by
  have cap := Four.small_class rect A i hi (fun j hj v => cl _ hi _ hj _ (words_mem a η v))
  have hi' := Set.ncard_union_le G J
  have floor := test_six A rect nz supp
  obtain ⟨p,b,pn,bn,rfl⟩ := short (by omega) nz supp
  have four : G.ncard = 4 := by
    rcases Four.split cl rect A.win.prep A.size i hi with same|few
    · have d := thrown_le pn same
      have := outside_cost A rect bn supp d
      omega
    omega
  refine ⟨four,by omega,?_⟩
  have mem : p ∈ Submodule.span K {pts a η i} := by
    by_contra out
    have d := throw_out A.win.prep cl i hi pn out
    have := outside_cost A rect bn supp (d.le.trans (by decide))
    omega
  apply (mem_matricesInto _ _).mpr
  rintro _ ⟨x,rfl⟩
  rw [vecMulLinear_apply,vecMul_transpose,vecMulVec_mulVec,op_smul_eq_smul]
  exact Submodule.smul_mem _ _ mem

end
end Length39.WideFour

#print axioms Length39.WideFour.packet

/-! Eight independent tests cannot have disjoint supports outside
one multiplier class if their rows all belong to a fixed plane. -/
namespace Length39.WideFour
open Matrix Module MMRank Projection44 Rank38 Square39 Moving39 Rank344 Five39 High39
open High39.Last High39.Growth High39.Planes High39.Tests Length39.Projected Length39.Joint SixRow
noncomputable section
open scoped Classical
variable {K I : Type*} [Field K] [Fintype I]
variable {a : Square K I} {η : V K} {S : Set (V K)} {n : ℕ}
variable {f g r s b : V K}


variable {ι : Type*} [Fintype ι] {p : V K} {R : Submodule K (V K)}

omit [Fintype I] in
theorem two_labels (dn : finrank K R = 2) (pn : p ≠ 0) (C : ι → M4 K)
    (li : LinearIndependent K C)
    (row : ∀ j, C j ∈ matricesInto R)
    (col : ∀ j, (C j).transpose ∈ matricesInto (S:=Fin 4) (Submodule.span K {p})) :
    Fintype.card ι ≤ 2 := by
  obtain ⟨v,hv⟩ := exists_dotProduct_eq_one _ pn
  let T : V K →ₗ[K] M4 K := vecMulVecBilin K K p
  have le : Submodule.span K (Set.range C) ≤ R.map T := by
    apply Submodule.span_le.mpr
    rintro _ ⟨j,rfl⟩
    refine ⟨v ᵥ* C j,(mem_matricesInto _ _).mp (row j) ⟨v,rfl⟩,?_⟩
    change vecMulVec p (v ᵥ* C j) = C j
    apply Matrix.ext_of_mulVec_single
    intro k
    have mem : C j *ᵥ Pi.single k 1 ∈ Submodule.span K {p} :=
      (mem_matricesInto _ _).mp (col j) ⟨Pi.single k 1,by rw [vecMulLinear_apply,vecMul_transpose]⟩
    obtain ⟨c,hc⟩ := Submodule.mem_span_singleton.mp mem
    rw [vecMulVec_mulVec,op_smul_eq_smul,← dotProduct_mulVec,← hc,dotProduct_smul,hv,smul_eq_mul,mul_one]
  rw [← finrank_span_eq_card li]
  exact (Submodule.finrank_mono le).trans ((Submodule.finrank_map_le _ _).trans_eq dn)

theorem count (J : Set I) (G : ι → Set I) (away : ∀ j, ∀ i ∈ G j, i ∉ J)
    (sep : ∀ j k, ∀ i ∈ G j, i ∈ G k → j = k) :
    (∑ j, (G j).ncard) + J.ncard ≤ Fintype.card I := by
  let P := Σ j, ↥(G j)
  let h : P → (Jᶜ : Set I) := fun x => ⟨x.2.val,away x.1 _ x.2.property⟩
  have inj : Function.Injective h := by
    rintro ⟨j,x⟩ ⟨k,y⟩ e
    have eq : x.val = y.val := congrArg Subtype.val e
    have jj := sep j k x.val x.property (eq.symm ▸ y.property)
    subst k
    rw [show x = y from Subtype.ext eq]
  have l := Fintype.card_le_of_injective h inj
  unfold P at l
  rw [Fintype.card_sigma,Set.fintypeCard_eq_ncard] at l
  simp_rw [Set.fintypeCard_eq_ncard] at l
  have total := J.ncard_add_ncard_compl
  rw [Nat.card_eq_fintype_card] at total
  omega

theorem no_packets [Infinite K] (A : Data a η S n) (rect : RectBound K 3 33)
    (dn : finrank K R = 2) (many : Fintype.card ι = 8)
    (C : ι → M4 K) (li : LinearIndependent K C) (row : ∀ j, C j ∈ matricesInto R)
    (J : Set I) (cl : High39.Last.Class a η J)
    (G : ι → Set I) (away : ∀ j, ∀ i ∈ G j, i ∉ J)
    (sep : ∀ j k, ∀ i ∈ G j, i ∈ G k → j = k)
    (supp : ∀ j, ∀ i ∉ G j ∪ J, a.toCoefficients.gamma (C j) i = 0) : False := by
  have cost := count J G away sep
  rw [A.size] at cost
  let L := {j | (G j).ncard ≤ 4}
  have low : L.Nonempty := by
    by_contra none
    have high : (∑ _j : ι, 5) ≤ ∑ j, (G j).ncard :=
      Finset.sum_le_sum (fun j _ => Nat.lt_of_not_ge (fun h => none ⟨j,h⟩))
    rw [Finset.sum_const,Finset.card_univ,many,smul_eq_mul] at high
    omega
  obtain ⟨j,hj⟩ := low
  have need := (test_six A rect (li.ne_zero j) (supp j)).trans (Set.ncard_union_le _ _)
  change (G j).ncard ≤ 4 at hj
  have extra : 2 ≤ J.ncard := by omega
  obtain ⟨i,hi⟩ := (Set.ncard_pos (Set.toFinite J)).mp (by omega)
  have budget : L.ncard ≤ 2 := by
    rw [← Set.fintypeCard_eq_ncard]
    exact two_labels dn (pts_nonzero A.win.prep i) (C ∘ Subtype.val)
      (li.comp _ Subtype.val_injective) (fun t => row t.val)
      (fun t => (packet A rect cl i hi (li.ne_zero t.val) (supp t.val) t.property).2.2)
  have total : (∑ _j : ι, 5) ≤ ∑ j, ((G j).ncard + if j ∈ L then 1 else 0) := by
    apply Finset.sum_le_sum
    intro k _
    split
    · next m =>
      have := (packet A rect cl i hi (li.ne_zero k) (supp k) m).1
      omega
    next m =>
      change ¬ (G k).ncard ≤ 4 at m
      omega
  rw [Finset.sum_const,Finset.card_univ,many,smul_eq_mul,Finset.sum_add_distrib] at total
  have times : (∑ k, if k ∈ L then 1 else (0 : ℕ)) = L.ncard := by
    rw [← Finset.sum_filter,Finset.sum_const,smul_eq_mul,mul_one]
    exact (Set.ncard_coe_finset (Finset.univ.filter (fun i => i ∈ L))).symm.trans
      (congrArg Set.ncard (by ext;simp))
  rw [times] at total
  omega

end
end Length39.WideFour

#print axioms Length39.WideFour.no_packets

/-! A basis can be chosen by reading eight of the label coordinates. -/
namespace Length39.WideFour
open Matrix Module MMRank Projection44 Rank38 Square39 Moving39 Rank344 Five39 High39
open High39.Last High39.Growth High39.Planes High39.Tests Length39.Projected Length39.Joint SixRow
noncomputable section
open scoped Classical
variable {K I : Type*} [Field K] [Fintype I]
variable {a : Square K I} {η : V K} {S : Set (V K)} {n : ℕ}
variable {f g r s b : V K}


variable {X : Type*} [AddCommGroup X] [Module K X] [FiniteDimensional K X]

def index (T : X →ₗ[K] I → K) (e : Fin 8 → I) : X →ₗ[K] Fin 8 → K :=
  LinearMap.pi fun j => (LinearMap.proj (e j)).comp T

theorem eight (T : X →ₗ[K] I → K) (dim : finrank K X = 8) (inj : Function.Injective T) :
    ∃ e : Fin 8 → I, Function.Bijective (index T e) := by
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
    apply inj
    rw [map_zero]
    funext i
    exact le (Submodule.subset_span (Set.mem_range_self i))
  have hi := LinearMap.finrank_le_finrank_of_injective ui
  have low := li.fintype_card_le_finrank
  rw [Module.finrank_fintype_fun_eq_card,dim] at hi
  rw [Subspace.dual_finrank_eq,dim] at low
  let E := Fintype.equivFinOfCardEq (le_antisymm low hi)
  refine ⟨a ∘ E.symm,?_⟩
  have h : Function.Injective (index T (a ∘ E.symm)) := by
    intro x y e
    apply ui
    funext i
    obtain ⟨j,rfl⟩ := E.symm.surjective i
    exact congrFun e j
  exact ⟨h,(LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (by rw [dim,Module.finrank_fintype_fun_eq_card,Fintype.card_fin])).mp h⟩

theorem chosen (T : X →ₗ[K] I → K) (dim : finrank K X = 8) (inj : Function.Injective T) :
    ∃ (e : Fin 8 → I) (x : Fin 8 → X), LinearIndependent K x ∧
      Function.Injective (index T e) ∧ ∀ j, index T e (x j) = Pi.single j 1 := by
  obtain ⟨e,h⟩ := eight T dim inj
  let E := LinearEquiv.ofBijective (index T e) h
  let x := fun j : Fin 8 => E.symm (Pi.single j 1)
  have eq (j) : index T e (x j) = Pi.single j 1 := E.apply_symm_apply _
  refine ⟨e,x,LinearIndependent.of_comp (index T e) ?_,h.1,eq⟩
  rw [show index T e ∘ x = ⇑(Pi.basisFun K (Fin 8)) by
    funext j;rw [Function.comp_apply,eq,Pi.basisFun_apply]]
  exact (Pi.basisFun _ _).linearIndependent

omit [Fintype I] [FiniteDimensional K X] in
theorem eigen {T M : X →ₗ[K] I → K} {e : Fin 8 → I} (inj : Function.Injective (index T e))
    {x : X} {j : Fin 8} (frame : index T e x = Pi.single j 1)
    (inside : M.range ≤ T.range) (van : ∀ i, T x i = 0 → M x i = 0) :
    ∃ c : K, M x = c • T x := by
  obtain ⟨y,hy⟩ := inside (show M x ∈ M.range from ⟨_,rfl⟩)
  let c := M x (e j)
  have e' : y = c • x := by
    apply inj
    rw [map_smul,frame]
    funext i
    change T y (e i) = c • (Pi.single j (1:K) : Fin 8 → K) i
    rw [hy,Pi.single_apply]
    split
    · next h => rw [h,smul_eq_mul,mul_one]
    next h =>
      rw [smul_zero]
      apply van
      exact (congrFun frame i).trans (Pi.single_eq_of_ne h _)
  exact ⟨c,by rw [← hy,e',map_smul]⟩

end
end Length39.WideFour

#print axioms Length39.WideFour.chosen
#print axioms Length39.WideFour.eigen

/-! A pair-free chart makes the coordinates omitted by a plane
a single full multiplier class. Choose a first row with exactly
these omitted coordinates. -/
namespace Length39.WideFour
open Matrix Module MMRank Projection44 Rank38 Square39 Moving39 Rank344 Five39 High39
open High39.Last High39.Growth High39.Planes High39.Tests Length39.Projected Length39.Joint SixRow
noncomputable section
open scoped Classical
variable {K I : Type*} [Field K] [Fintype I]
variable {a : Square K I} {η : V K} {S : Set (V K)} {n : ℕ}
variable {f g r s b : V K}


variable {H R : Submodule K (V K)} {u v : V K}

abbrev dead (a : Square K I) (η : V K) (H : Submodule K (V K)) :=
  {i | ∀ x ∈ H, words a η x i = 0}

theorem dead_class (A : Data a η S n) (dh : finrank K H = 2)
    (hf : H ≤ coordinateHyperplane f) (pf : PairFree a η f) :
    High39.Last.Class a η (dead a η H) := by
  have one (i) (hi : i ∈ dead a η H) : pts a η i ∈ coordinateOrthogonal H := by
    intro x hx
    exact (words_apply a η x i).symm.trans (hi x hx)
  intro i hi j hj
  have cap : finrank K (labelPlane a η i j) < 2 := by
    have le := sup_le ((Submodule.span_singleton_le_iff_mem _ _).mpr (one i hi))
      ((Submodule.span_singleton_le_iff_mem _ _).mpr (one j hj))
    have strict := Submodule.finrank_lt_finrank_of_lt
      (lt_of_le_not_ge le (fun h => pf i j (h (fun x hx => (dotProduct_comm x f).trans (hf hx)))))
    rw [finrank_coordinateOrthogonal,dh,Fintype.card_fin] at strict
    exact strict
  have mn := pts_nonzero A.win.prep i
  have eq := Submodule.eq_of_le_of_finrank_le
    (show Submodule.span K {pts a η i} ≤ labelPlane a η i j from le_sup_left)
    (by rw [finrank_span_singleton mn];exact Nat.le_of_lt_succ cap)
  obtain ⟨c,e⟩ := Submodule.mem_span_singleton.mp
    (eq.ge (Submodule.mem_sup_right (Submodule.mem_span_singleton_self _)))
  obtain ⟨r,hr⟩ := unit_row A.win.prep
  have w : r ⬝ᵥ pts a η j = 1 := by rw [← words_apply,hr];rfl
  rw [← e,dotProduct_smul,← words_apply,hr] at w
  have cj : c = 1 := by simpa using w
  rw [cj,one_smul] at e
  rintro _ ⟨B,hB,rfl⟩
  obtain ⟨x,hx⟩ := hyperplaneInput_surjective η A.win.prep.hη ⟨B,hB⟩
  rw [← show (hyperplaneInput η x).val = B from congrArg Subtype.val hx]
  change words a η x i = words a η x j
  rw [words_apply,words_apply,e]

theorem clean_choice [Infinite K] (A : Data a η S n) (dh : finrank K H = 2) :
    ∃ u ∈ H, u ≠ 0 ∧ (∀ i, words a η u i = 0 → i ∈ dead a η H) ∧
      ∃ v ∈ H, v ∉ Submodule.span K {u} := by
  let P (i : I) : Submodule K H :=
    if i ∈ dead a η H then ⊥ else ((LinearMap.proj i).comp ((words a η).domRestrict H)).ker
  have proper (i) : P i ≠ ⊤ := by
    unfold P
    split
    · have _ : Nontrivial H := Module.nontrivial_of_finrank_pos (R:=K) (by omega)
      exact bot_ne_top
    next live =>
      intro eq
      exact live (fun x hx => LinearMap.mem_ker.mp (eq.ge
        (show (⟨x,hx⟩ : H) ∈ (⊤ : Submodule K H) from trivial)))
  obtain ⟨w,hw⟩ := Submodule.exists_forall_notMem_of_forall_ne_top P proper
  have wn : w.val ≠ 0 := by
    obtain ⟨i⟩ := Fintype.card_pos_iff.mp (show 0 < Fintype.card I by rw [A.size];decide)
    exact fun h => hw i ((show w = 0 from Subtype.ext h).symm ▸ Submodule.zero_mem _)
  have out : ¬ H ≤ Submodule.span K {w.val} := by
    intro le
    have d := Submodule.finrank_mono le
    rw [dh,finrank_span_singleton wn] at d
    contradiction
  refine ⟨w.val,w.property,wn,?_,Set.not_subset.mp out⟩
  intro i zi
  by_contra live
  apply hw i
  unfold P
  split
  · next h => exact (live h).elim
  exact LinearMap.mem_ker.mpr zi

def testMap (a : Square K I) (η : V K) (R : Submodule K (V K)) (u : V K) :
    matricesInto (S:=Fin 4) R →ₗ[K] I → K :=
  (LinearMap.mulLeft K (words a η u)).comp (a.toCoefficients.gamma.domRestrict _)

theorem testMap_inj [Infinite K] (A : Data a η S n) (rect : RectBound K 3 33)
    (cl : High39.Last.Class a η (dead a η H))
    (clean : ∀ i, words a η u i = 0 → i ∈ dead a η H) : Function.Injective (testMap a η R u) := by
  have small : (dead a η H).ncard ≤ 3 := by
    rcases (dead a η H).eq_empty_or_nonempty with e|⟨i,hi⟩
    · rw [e,Set.ncard_empty];decide
    exact Four.small_class rect A i hi (fun j hj v => cl _ hi _ hj _ (words_mem _ _ _))
  apply (injective_iff_map_eq_zero _).mpr
  intro C h
  apply Subtype.ext
  by_contra nz
  have six := test_six (G:=dead a η H) A rect (show C.val ≠ 0 from nz)
    (fun i hi => (mul_eq_zero.mp (congrFun h i)).resolve_left (mt (clean i) hi))
  omega

end
end Length39.WideFour

#print axioms Length39.WideFour.clean_choice
#print axioms Length39.WideFour.testMap_inj

/-! On a common plane of blocked rows the restricted dual image has
dimension at most eight. Its dual contains each row product. -/
namespace Length39.WideFour
open Matrix Module MMRank Projection44 Rank38 Square39 Moving39 Rank344 Five39 High39
open High39.Last High39.Growth High39.Planes High39.Tests Length39.Projected Length39.Joint SixRow
noncomputable section
open scoped Classical
variable {K I : Type*} [Field K] [Fintype I]
variable {a : Square K I} {η : V K} {S : Set (V K)} {n : ℕ}
variable {f g r s b : V K}


variable {H R : Submodule K (V K)} {u v : V K}

def view (H R : Submodule K (V K)) : Double K →ₗ[K] (H → R → V K) where
  toFun t u x := t u.val x.val
  map_add' := by intros;rfl
  map_smul' := by intros;rfl

def scalar (H R : Submodule K (V K)) : Dual K R →ₗ[K] (H → R → V K) where
  toFun s u x := s x • u.val
  map_add' := by intro s t;funext u x;exact add_smul _ _ _
  map_smul' := by intro c s;funext u x;exact mul_smul _ _ _

theorem diag_only (van : ∀ u ∈ H, ∀ x ∈ R, response a η u x = 0) :
    (combined a η).map (view H R) ≤ (scalar H R).range := by
  rintro _ ⟨_,h,rfl⟩
  obtain ⟨_,⟨P,rfl⟩,_,⟨s,rfl⟩,rfl⟩ := Submodule.mem_sup.mp h
  refine ⟨(dotProductBilin K K s).domRestrict R,?_⟩
  funext u x
  change (s ⬝ᵥ x.val) • u.val = P (normalizedRead a η u.val x.val) + (s ⬝ᵥ x.val) • u.val
  rw [show normalizedRead a η u.val x.val = 0 from
    Subtype.ext (van _ u.property _ x.property),map_zero,zero_add]

theorem dual_view [IsAlgClosed K] (B : Box a η S) (dr : finrank K R = 2)
    (van : ∀ u ∈ H, ∀ x ∈ R, response a η u x = 0) :
    finrank K ((view H R).comp (dualTest a η)).range ≤ 8 := by
  let _ : AddCommGroup (Double K) := LinearMap.addCommGroup
  have e₁ := count_kernel (view H R) (combined a η)
  have e₂ := count_kernel (view H R) (dualTest a η).range
  have sub : combined a η ≤ (dualTest a η).range := combined_sub B.data.win.prep.hη
  have le := Submodule.finrank_mono (inf_le_inf_right (view H R).ker sub)
  have hi := (Submodule.finrank_mono (diag_only van)).trans (LinearMap.finrank_range_le _)
  rw [Subspace.dual_finrank_eq,dr] at hi
  rw [B.dual] at e₂
  rw [CleanRows.twenty B.data B.full.ge B.dim] at e₁
  rw [LinearMap.range_comp]
  omega

theorem dot_test (a : Square K I) (η u : V K) (x : I → K) (C : M4 K) :
    x ⬝ᵥ (words a η u * a.toCoefficients.gamma C) = trace (C * answer a η u x) := by
  rw [trace_mul_comm,answer,LinearMap.comp_apply,LinearMap.mulLeft_apply,gammaOut,
    Fintype.linearCombination_apply,Matrix.sum_mul,trace_sum]
  unfold dotProduct
  apply Finset.sum_congr rfl
  intro i _
  rw [Pi.mul_apply,Matrix.smul_mul,trace_smul,smul_eq_mul,Pi.mul_apply]
  change x i * (words a η u i * trace (a.W i * C)) = words a η u i * x i * trace (a.W i * C)
  ring

theorem viewed (hu : u ∈ H) :
    (testMap a η R u).range ≤ coordinateOrthogonal ((view H R).comp (dualTest a η)).ker := by
  rintro _ ⟨C,rfl⟩ x hx
  have z : C.val * answer a η u x = 0 := by
    apply rowLinearEquiv.injective
    rw [rowLinearEquiv_apply,map_zero]
    apply LinearMap.ext
    intro v
    rw [vecMulLinear_apply,← vecMul_vecMul,LinearMap.zero_apply]
    have mem := (mem_matricesInto _ _).mp C.property
      (show v ᵥ* C.val ∈ C.val.vecMulLinear.range from ⟨v,rfl⟩)
    have h := congrFun (congrFun (LinearMap.mem_ker.mp hx) ⟨u,hu⟩) ⟨_,mem⟩
    change rowLinearEquiv (answer a η u x) (v ᵥ* C.val) = 0 at h
    rwa [rowLinearEquiv_apply,vecMulLinear_apply] at h
  change x ⬝ᵥ (words a η u * a.toCoefficients.gamma C.val) = 0
  rw [dot_test,z,trace_zero]

theorem invariant [IsAlgClosed K] (B : Box a η S) (dr : finrank K R = 2)
    (van : ∀ u ∈ H, ∀ x ∈ R, response a η u x = 0)
    (hu : u ∈ H) (hv : v ∈ H) (inj : Function.Injective (testMap a η R u)) :
    (testMap a η R v).range ≤ (testMap a η R u).range := by
  let U := (view H R).comp (dualTest a η)
  have sz := U.finrank_range_add_finrank_ker
  rw [Module.finrank_fintype_fun_eq_card,B.data.size] at sz
  have high : finrank K U.range ≤ 8 := dual_view B dr van
  have d : finrank K (coordinateOrthogonal U.ker) ≤ 8 := by
    rw [finrank_coordinateOrthogonal,B.data.size]
    omega
  have eq := Submodule.eq_of_le_of_finrank_le (viewed (a:=a) (η:=η) (R:=R) hu) (by
    rw [LinearMap.finrank_range_of_inj inj,finrank_matricesInto,Fintype.card_fin,dr]
    exact d)
  exact (viewed hv).trans eq.ge

end
end Length39.WideFour

#print axioms Length39.WideFour.invariant

/-! A pair-free chart cannot contain a plane whose full evaluation
image lies in a fixed plane. -/
namespace Length39.WideFour
open Matrix Module MMRank Projection44 Rank38 Square39 Moving39 Rank344 Five39 High39
open High39.Last High39.Growth High39.Planes High39.Tests Length39.Projected Length39.Joint SixRow
noncomputable section
open scoped Classical
variable {K I : Type*} [Field K] [Fintype I]
variable {a : Square K I} {η : V K} {S : Set (V K)} {n : ℕ}
variable {f g r s b : V K}


variable {H R : Submodule K (V K)} {u v : V K}

namespace Box
variable [IsAlgClosed K] (B : Box a η S)
include B

theorem no_flat (hf : f ∈ S) (pf : PairFree a η f)
    (dh : finrank K H = 2) (sub : H ≤ coordinateHyperplane f)
    (dr : finrank K R = 2) (van : ∀ u ∈ H, ∀ x ∈ R, response a η u x = 0) : False := by
  obtain ⟨u,hu,un,clean,v,hv,out⟩ := clean_choice B.data dh
  let J := dead a η H
  let T := testMap a η R u
  let M := testMap a η R v
  have cl := dead_class B.data dh sub pf
  have inj : Function.Injective T := testMap_inj B.data B.rect cl clean
  have inc : M.range ≤ T.range := invariant B dr van hu hv inj
  have size : finrank K (matricesInto (S:=Fin 4) R) = 8 := by
    rw [finrank_matricesInto,Fintype.card_fin,dr]
  obtain ⟨e,x,li,det,frame⟩ := chosen T size inj
  have kill (j : Fin 8) (i : I) (z : T (x j) i = 0) : M (x j) i = 0 := by
    change words a η u i * a.toCoefficients.gamma (x j).val i = 0 at z
    change words a η v i * a.toCoefficients.gamma (x j).val i = 0
    rcases mul_eq_zero.mp z with left|right
    · rw [clean _ left v hv,zero_mul]
    rw [right,mul_zero]
  choose t scale using fun j => eigen det (frame j) inc (kill j)
  let w := fun j => v - t j • u
  have wn (j) : w j ≠ 0 := fun h =>
    out (Submodule.mem_span_singleton.mpr ⟨t j,(sub_eq_zero.mp h).symm⟩)
  have hw (j) : w j ∈ coordinateHyperplane f := sub (H.sub_mem hv (H.smul_mem _ hu))
  let C (j : Fin 8) := (x j).val
  have test (j : Fin 8) : C j ∈ a.toCoefficients.supportedTests (ZeroSet a η (w j)) := by
    apply (Coefficients.mem_supportedTests _ _ _).mpr
    intro i hi
    apply (mul_eq_zero.mp (show words a η (w j) i * a.toCoefficients.gamma (C j) i = 0 from ?_)).resolve_left hi
    have l := congrFun (scale j) i
    change words a η v i * a.toCoefficients.gamma (C j) i =
      t j * (words a η u i * a.toCoefficients.gamma (C j) i) at l
    unfold w
    rw [map_sub,map_smul,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,sub_mul,mul_assoc,l,sub_self]
  have ind : LinearIndependent K C := li.map' _ (Submodule.ker_subtype _)
  have distinct : Function.Injective t := by
    intro j k same
    by_contra ne
    have small := Four.row_supported_one B.rect B.data hf ⟨_,hw j⟩
      (fun h => wn j (congrArg Subtype.val h))
    have eq := Submodule.eq_of_le_of_finrank_le
      ((Submodule.span_singleton_le_iff_mem _ _).mpr (test j))
      (small.trans_eq (finrank_span_singleton (ind.ne_zero j)).symm)
    have weq : w j = w k := by unfold w;rw [same]
    obtain ⟨c,hc⟩ := Submodule.mem_span_singleton.mp (eq.ge
      (show C k ∈ a.toCoefficients.supportedTests (ZeroSet a η (w j)) from weq.symm ▸ test k))
    have z : c • x j = x k := Subtype.ext hc
    have l := congrArg (index T e) z
    rw [map_smul,frame,frame] at l
    have e' := congrFun l k
    rw [Pi.smul_apply,Pi.single_eq_of_ne (Ne.symm ne),Pi.single_eq_same,smul_zero] at e'
    exact zero_ne_one e'
  let G (j : Fin 8) := {i | T (x j) i ≠ 0}
  apply no_packets B.data B.rect dr (Fintype.card_fin 8) C ind (fun j => (x j).property) J cl G
  · intro j i hi hj
    apply hi
    change words a η u i * a.toCoefficients.gamma (C j) i = 0
    rw [hj u hu,zero_mul]
  · intro j k i hj hk
    have zero (l : Fin 8) (hl : i ∈ G l) : words a η (w l) i = 0 := by
      by_contra ne
      have z := (Coefficients.mem_supportedTests _ _ _).mp (test l) i ne
      exact hl (show words a η u i * a.toCoefficients.gamma (C l) i = 0 by rw [z,mul_zero])
    have live : words a η u i ≠ 0 := fun e => hj (show words a η u i *
      a.toCoefficients.gamma (C j) i = 0 by rw [e,zero_mul])
    have z₁ := zero j hj
    have z₂ := zero k hk
    unfold w at z₁ z₂
    simp only [map_sub,map_smul,Pi.sub_apply,Pi.smul_apply,smul_eq_mul] at z₁ z₂
    exact distinct (mul_right_cancel₀ live ((sub_eq_zero.mp z₁).symm.trans (sub_eq_zero.mp z₂)))
  intro j i outside
  have zi : T (x j) i = 0 := by_contra (fun h => outside (Or.inl h))
  exact (mul_eq_zero.mp zi).resolve_left (fun z => outside (Or.inr (clean i z)))
end Box

end
end Length39.WideFour

#print axioms Length39.WideFour.Box.no_flat
