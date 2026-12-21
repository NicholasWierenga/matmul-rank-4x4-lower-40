module

public import FourCount40

@[expose] public section

/-! A crossed rank bound after removing one first coefficient per multiplier class. -/
namespace Length39.ClassCross
open Matrix Module MMRank Projection44 Rank38 Square39 Moving39 Rank344 Five39 High39
open High39.Last
noncomputable section
open scoped Classical
variable {K I : Type*} [Field K] [Fintype I] {a : Square K I} {η s t : V K}

theorem effective (a : Square K I) (hn : η ≠ 0) (t : V K) (J : Set I) (small : J.ncard ≤ 3) :
    ∃ D : Submodule K (M4 K), 6 ≤ finrank K D ∧ ∀ B ∈ D, B *ᵥ η = 0 ∧
      (∀ i ∈ J, a.toCoefficients.beta B i = 0) ∧ t ᵥ* B = 0 := by
  let H := coordinateHyperplane η
  let F := matricesInto (S:=Fin 4) H
  have dh : finrank K H = 3 := Nat.add_right_cancel (hyper_dim _ hn)
  have df : finrank K F = 12 := by unfold F;rw [finrank_matricesInto,Fintype.card_fin,dh]
  let L : F →ₗ[K] H := ((Full.rowEval t).domRestrict F).codRestrict H
    (fun B => (mem_matricesInto _ _).mp B.property ⟨t,rfl⟩)
  let Q : F →ₗ[K] (J → K) := LinearMap.pi fun i =>
    ((LinearMap.proj i.val).comp a.toCoefficients.beta).domRestrict F
  let T := L.prod Q
  have cap := T.range.finrank_le
  rw [finrank_prod,finrank_fintype_fun_eq_card,Set.fintypeCard_eq_ncard,dh] at cap
  have cost := T.finrank_range_add_finrank_ker
  rw [df] at cost
  have low := (show ∀ a b d : ℕ, a ≤ 3+d → d ≤ 3 → a+b=12 → 6 ≤ b by omega) _ _ _ cap small cost
  refine ⟨T.ker.map F.subtype,by rw [Submodule.finrank_map_subtype_eq];exact low,?_⟩
  rintro _ ⟨B,hB,rfl⟩
  have eq := LinearMap.mem_ker.mp hB
  exact ⟨High39.Last.base_zero B.property,fun i hi => congrFun (congrArg Prod.snd eq) ⟨i,hi⟩,
    congrArg Subtype.val (congrArg Prod.fst eq)⟩

def Picks (a : Square K I) (η : V K) (b : I → I) : Prop :=
  (∀ i, pts a η (b i) = pts a η i) ∧ ∀ i j, pts a η i = pts a η j → b i = b j

theorem picks (a : Square K I) (η : V K) (hr : Fintype.card I = 39) :
    ∃ b, Picks a η b := by
  let _ : Nonempty I := Fintype.card_pos_iff.mp (by omega)
  let F := pts a η
  exact ⟨fun i => Function.invFun F (F i),fun i => Function.invFun_eq ⟨i,rfl⟩,
    fun i j e => congrArg (Function.invFun F) e⟩

variable {b : I → I}
abbrev active (a : Square K I) (b : I → I) := {i | a.U i ≠ a.U (b i)}
def diff (a : Square K I) (b : I → I) (i : I) := a.U i - a.U (b i)

theorem Picks.rank (hb : Picks a η b) (p : Prepared a η) (i) (hi : i ∈ active a b) :
    (diff a b i).rank ≤ 1 := by
  have pn := pts_nonzero p i
  have e : a.U (b i) *ᵥ η = a.U i *ᵥ η := hb.1 i
  have prop := p.hdir i (b i) (by intro r s;rw [e,mul_comm])
  obtain ⟨one,two⟩ := common_columns (a.U i) (a.U (b i)) η _ pn rfl (hb.1 i) hi prop
  have sub : (diff a b i).transpose ∈
      matricesInto (S:=Fin 4) (Submodule.span K {pts a η i}) := by
    rw [diff,transpose_sub]
    exact Submodule.sub_mem _ one two
  rw [← rank_transpose,matrix_rank_eq_finrank_rowRange]
  exact (Submodule.finrank_mono ((mem_matricesInto _ _).mp sub)).trans_eq (finrank_span_singleton pn)

theorem Picks.limit [Infinite K] (hb : Picks a η b) (rect : RectBound K 3 33)
    (p : Prepared a η) (hr : Fintype.card I = 39) : (active a b).ncard ≤ 19 := by
  let G := active a b
  have key (i j : G) (e : b i = b j) : i = j := by
    let U := {k | b k = b i}
    have same : High39.Last.Class a η U := by
      intro x hx y hy m hm
      have eq : pts a η x = pts a η y :=
        (hb.1 x).symm.trans ((congrArg (pts a η) (show b x = b y from
          Eq.trans hx (Eq.symm hy))).trans (hb.1 y))
      obtain ⟨B,hB,rfl⟩ := hm
      obtain ⟨u,hu⟩ := hyperplaneInput_surjective η p.hη ⟨B,hB⟩
      rw [← show (hyperplaneInput η u).val = B from congrArg Subtype.val hu]
      change words a η u x = words a η u y
      rw [words_apply,words_apply,eq]
    have mem : b i ∈ U := hb.2 _ _ (hb.1 i)
    have cap := (Four.split same rect p hr _ mem).resolve_left (fun all => i.property (all i rfl))
    by_contra ne
    have inc : insert (b i) ({i.val,j.val} : Set I) ⊆ U :=
      Set.insert_subset_iff.mpr ⟨mem,Set.insert_subset_iff.mpr
        ⟨rfl,Set.singleton_subset_iff.mpr e.symm⟩⟩
    have no : b i ∉ ({i.val,j.val} : Set I) := by
      rintro (h|h)
      · exact i.property (congrArg a.U (Eq.symm h))
      exact j.property (congrArg a.U ((Eq.symm (show b i = j.val from h)).trans e))
    have cost := (Set.ncard_mono inc).trans cap
    rw [Set.ncard_insert_of_notMem no,Set.ncard_pair (fun h => ne (Subtype.ext h))] at cost
    contradiction
  have off (i j : G) : i.val ≠ b j := by
    intro e
    have same : b i = b j := hb.2 _ _ ((congrArg (pts a η) e).trans (hb.1 j))
    exact i.property (congrArg a.U (e.trans same.symm))
  let F : G ⊕ G → I := Sum.elim Subtype.val (fun i => b i.val)
  have inj : Function.Injective F := by
    rintro (i|i) (j|j) h
    · exact congrArg Sum.inl (Subtype.ext h)
    · exact (off i j h).elim
    · exact (off j i h.symm).elim
    exact congrArg Sum.inr (key _ _ h)
  have cost := Fintype.card_le_of_injective F inj
  rw [Fintype.card_sum,Set.fintypeCard_eq_ncard,hr] at cost
  change G.ncard ≤ 19
  omega

theorem Picks.cancel (hb : Picks a η b) (w : I → K) (x : V K)
    (quiet : ∀ i : I, x ᵥ* (∑ j : {j : I // pts a η j = pts a η i},
      w j.val • a.W j.val) = 0) (L : I → K) :
    (∑ i, (L (b i) * w i) • (x ᵥ* a.W i)) = 0 := by
  rw [← Fintype.sum_fiberwise b]
  apply Finset.sum_eq_zero
  intro i _
  by_cases hit : ∃ j, b j = i
  · obtain ⟨k,hk⟩ := hit
    have fixed : b i = i := by rw [← hk];exact hb.2 _ _ (hb.1 k)
    have e (j) : b j = i ↔ pts a η j = pts a η i := by
      exact ⟨fun h => (hb.1 j).symm.trans (congrArg (pts a η) h),
        fun h => (hb.2 _ _ h).trans fixed⟩
    have q := quiet i
    rw [vecMul_sum] at q
    rw [show (0 : V K) = L i • (0 : V K) from (smul_zero _).symm,← q,Finset.smul_sum]
    apply Fintype.sum_equiv (Equiv.subtypeEquivRight e)
    intro j
    rw [j.property,vecMul_smul,mul_smul]
    rfl
  have no : IsEmpty {j : I // b j = i} := ⟨fun j => hit ⟨_,j.property⟩⟩
  exact Fintype.sum_empty _

theorem Picks.modified (hb : Picks a η b) (B A : M4 K) (x : V K)
    (quiet : ∀ i : I, x ᵥ* (∑ j : {j : I // pts a η j = pts a η i},
      a.toCoefficients.beta B j.val • a.W j.val) = 0) :
    x ᵥ* (B*A) = ∑ i, (trace (diff a b i * A) * a.toCoefficients.beta B i) • (x ᵥ* a.W i) := by
  have e := hb.cancel _ x quiet (fun i => trace (a.U i * A))
  simp only [diff,trace_sub,sub_mul,sub_smul,Finset.sum_sub_distrib,e,sub_zero]
  rw [a.exact_formula,Coefficients.evaluate,vecMul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [vecMul_smul]
  rfl

theorem Picks.crossing (hb : Picks a η b) (p : Prepared a η) (one : s ⬝ᵥ t = 1)
    (D : Submodule K (M4 K)) (kill : ∀ B ∈ D, t ᵥ* B = 0)
    (quiet : ∀ B ∈ D, ∀ x : V K, s ⬝ᵥ x = 0 → ∀ i : I,
      x ᵥ* (∑ j : {j : I // pts a η j = pts a η i}, a.toCoefficients.beta B j.val • a.W j.val) = 0) :
    4 * finrank K D ≤ (active a b).ncard := by
  let G := active a b
  choose u v he using fun i : G =>
    exists_vecMulVec_of_rank_le_one (diff a b i.val) (hb.rank p i.val i.property)
  let β := a.toCoefficients.beta.domRestrict D
  let g : (Fin 4 → D) →ₗ[K] (G → K) :=
    LinearMap.pi fun i => ∑ j : Fin 4, u i j •
      (((LinearMap.proj i.val).comp β).comp (LinearMap.proj j))
  have form (A : Fin 4 → D) (i : G) :
      g A i = ∑ j, u i j * a.toCoefficients.beta (A j).val i.val := by
    simp [g,LinearMap.sum_apply,β]
  have inj : Function.Injective g := by
    apply (injective_iff_map_eq_zero g).mpr
    intro A hA
    have zero (q : Fin 4) (x : V K) (hx : s ⬝ᵥ x = 0) :
        x ᵥ* (∑ j : Fin 4, (A j).val * Matrix.single q j 1) = 0 := by
      rw [vecMul_sum]
      simp_rw [fun j => hb.modified (A j).val (Matrix.single q j 1) x (quiet _ (A j).property x hx)]
      rw [Finset.sum_comm]
      apply Finset.sum_eq_zero
      intro i _
      rw [← Finset.sum_smul]
      by_cases hi : i ∈ G
      · let k : G := ⟨i,hi⟩
        have tr (j : Fin 4) : trace (diff a b i * Matrix.single q j 1) = u k j * v k q := by
          rw [← show vecMulVec (u k) (v k) = diff a b i from he k]
          simp [trace,Matrix.mul_apply,Matrix.single_apply,vecMulVec,ite_and]
        have e : (∑ j, trace (diff a b i * Matrix.single q j 1) * a.toCoefficients.beta (A j).val i)
            = v k q * g A k := by
          rw [form,Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro j _
          rw [tr]
          change u k j * v k q * a.toCoefficients.beta (A j).val i =
            v k q * (u k j * a.toCoefficients.beta (A j).val i)
          ring
        rw [e,hA,Pi.zero_apply,mul_zero,zero_smul]
      have eq : a.U i = a.U (b i) := not_not.mp hi
      simp [diff,eq]
    have all (q : Fin 4) : (∑ j : Fin 4, (A j).val * Matrix.single q j 1) = 0 := by
      let C := ∑ j : Fin 4, (A j).val * Matrix.single q j 1
      have tc : t ᵥ* C = 0 := by
        unfold C
        rw [vecMul_sum]
        apply Finset.sum_eq_zero
        intro j _
        rw [← vecMul_vecMul,kill _ (A j).property,zero_vecMul]
      apply rowLinearEquiv.injective
      rw [rowLinearEquiv_apply,map_zero]
      apply LinearMap.ext
      intro x
      have h := zero q (x - (s ⬝ᵥ x) • t)
        (by rw [dotProduct_sub,dotProduct_smul,one,smul_eq_mul,mul_one,sub_self])
      change (x - (s ⬝ᵥ x) • t) ᵥ* C = 0 at h
      rw [sub_vecMul,smul_vecMul,tc,smul_zero,sub_zero] at h
      exact h
    funext j
    apply Subtype.ext
    ext r q
    have h := congrArg (fun C : M4 K => C r j) (all q)
    simpa [Matrix.sum_apply,Matrix.mul_apply,Matrix.single_apply,ite_and] using h
  have le := LinearMap.finrank_le_finrank_of_injective inj
  rw [Module.finrank_pi_fintype,Module.finrank_fintype_fun_eq_card,Set.fintypeCard_eq_ncard] at le
  simpa [G] using le

end
end Length39.ClassCross

namespace Length39
open Matrix Module MMRank Projection44 Rank38 Square39 Moving39 Rank344 Five39 High39
open scoped Classical
variable {K I : Type*} [Field K] [Fintype I] {a : Square K I} {η s : V K}

theorem class_cross [Infinite K] (rect : RectBound K 3 33) (p : Prepared a η)
    (hr : Fintype.card I = 39) (sn : s ≠ 0) (J : Set I) (small : J.ncard ≤ 3)
    (quiet : ∀ i : I, ∀ B : M4 K, B *ᵥ η = 0 → (∀ j ∈ J, a.toCoefficients.beta B j = 0) →
      ∀ x : V K, s ⬝ᵥ x = 0 →
        x ᵥ* (∑ j : {j : I // pts a η j = pts a η i},
          a.toCoefficients.beta B j.val • a.W j.val) = 0) : False := by
  obtain ⟨t,ht⟩ := exists_dotProduct_eq_one _ sn
  obtain ⟨D,d,g⟩ := ClassCross.effective a p.hη t J small
  obtain ⟨b,hb⟩ := ClassCross.picks a η hr
  have low := hb.crossing p ((dotProduct_comm _ _).trans ht) D
    (fun _ h => (g _ h).2.2)
    (fun B h x hx i => quiet i B (g _ h).1 (g _ h).2.1 x hx)
  have high := hb.limit rect p hr
  omega

end Length39

#print axioms Length39.class_cross

