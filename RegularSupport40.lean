module

public import RegularNormalLift40
public import StarNozero40

@[expose] public section

/-! No fixed nonzero defect can be supported on a set carrying at most one test
when all the relevant full directions lift there. -/
namespace Length39.Three
open Matrix Module MMRank Projection44 Rank38 Square39 Moving39 Rank344 Five39 High39
open High39.Last
noncomputable section
variable {K I : Type*} [Field K] [Fintype I]
variable {c : I → Kˣ} {S : Set (V K)} {r s x y g t : V K}
variable {a : Square K I} {η f : V K} {J : Chart K} {R : Test K} {u v : P3 K}


abbrev axis (a : Square K I) (η f : V K) := {i | pts a η i ∈ Submodule.span K {f}}

theorem axis_class (p : Prepared a η) : High39.Last.Class a η (axis a η f) := by
  obtain ⟨v,hv⟩ := unit_row p
  have all (i) (h : i ∈ axis a η f) :
      (v ⬝ᵥ f) • pts a η i = f := by
    obtain ⟨c,hc⟩ := Submodule.mem_span_singleton.mp h
    have eq : v ⬝ᵥ pts a η i = 1 := (words_apply _ _ _ _).symm.trans (congrFun hv i)
    rw [← hc,dotProduct_smul,smul_eq_mul] at eq
    rw [← hc,smul_smul,mul_comm,eq,one_smul]
  intro i hi j hj m hm
  have nz : v ⬝ᵥ f ≠ 0 := by
    intro e
    have z := all i hi
    rw [e,zero_smul] at z
    obtain ⟨c,h⟩ := Submodule.mem_span_singleton.mp
      (show pts a η i ∈ Submodule.span K {f} from hi)
    exact pts_nonzero p i (by rw [← h,← z,smul_zero])
  have eq := smul_right_injective (M:=V K) nz ((all i hi).trans (all j hj).symm)
  obtain ⟨B,hB,rfl⟩ := hm
  obtain ⟨u,hu⟩ := hyperplaneInput_surjective η p.hη ⟨B,hB⟩
  rw [← show (hyperplaneInput η u).val = B from congrArg Subtype.val hu]
  change words a η u i = words a η u j
  rw [words_apply,words_apply,eq]

theorem axis_dim [Infinite K] (rect : RectBound K 3 33) (p : Prepared a η)
    (hr : Fintype.card I = 39) (f : V K) :
    finrank K (Submodule.span K (a.U '' axis a η f)) ≤ 2 := by
  rcases (axis a η f).eq_empty_or_nonempty with z|⟨i,hi⟩
  · rw [z,Set.image_empty,Submodule.span_empty,finrank_bot];decide
  rcases Four.split (axis_class p) rect p hr i hi with eq|small
  · have le : Submodule.span K (a.U '' axis a η f) ≤ Submodule.span K {a.U i} := by
      apply Submodule.span_le.mpr
      rintro _ ⟨j,hj,rfl⟩
      rw [eq j hj]
      exact Submodule.mem_span_singleton_self _
    exact (Submodule.finrank_mono le).trans
      ((finrank_span_singleton (p.hn i).1).le.trans (by decide))
  exact (a.finrank_span_coefficients_le_ncard _).trans small

theorem test_big [Infinite K] (rect : RectBound K 3 33) (p : Prepared a η)
    (hr : Fintype.card I = 39) {G : Set I}
    (small : finrank K (Submodule.span K (a.U '' G)) ≤ 4) {C : M4 K}
    (test : C ∈ a.toCoefficients.supportedTests G) : C = 0 := by
  by_contra cn
  obtain ⟨x,hx⟩ : ∃ x : V K, C *ᵥ x ≠ 0 := by
    by_contra! zero
    apply cn
    ext i j
    simpa using congrFun (zero (Pi.single j 1)) i
  let v := C *ᵥ x
  let F : V K →ₗ[K] M4 K := vecMulVecBilin K K v
  have inj : Function.Injective F := by
    apply (injective_iff_map_eq_zero _).mpr
    exact fun y e => ((outerProduct_eq_zero_iff _ _).mp e).resolve_left hx
  have sub : F.range ≤ Submodule.span K (a.U '' G) := by
    rintro _ ⟨y,rfl⟩
    change vecMulVec (C *ᵥ x) y ∈ _
    rw [← mul_vecMulVec]
    exact a.mul_mem_span_of_gamma_supported _ _ ((Coefficients.mem_supportedTests _ _ _).mp test) _
  have dim : finrank K F.range = 4 :=
    (LinearMap.finrank_range_of_inj inj).trans (by simp [V])
  have eq := Submodule.eq_of_le_of_finrank_le sub (small.trans_eq dim.symm)
  have inc : G ⊆ axis a η v := by
    intro i hi
    obtain ⟨y,hy⟩ := eq.ge (Submodule.subset_span (show a.U i ∈ a.U '' G from ⟨i,hi,rfl⟩))
    apply Submodule.mem_span_singleton.mpr
    change ∃ c, c • v = a.U i *ᵥ η
    rw [← hy]
    exact ⟨y ⬝ᵥ η,(show vecMulVec v y *ᵥ η = (y ⬝ᵥ η) • v by
      rw [vecMulVec_mulVec,op_smul_eq_smul]).symm⟩
  have low := (Submodule.finrank_mono (sub.trans
    (Submodule.span_mono (Set.image_mono inc)))).trans (axis_dim rect p hr v)
  rw [dim] at low
  contradiction

variable {q : I → K} {G : Set I} {H : Submodule K (V K)}

def supportedLift (a : Square K I) (η f : V K) (G : Set I) (q : I → K) : Prop :=
  ∃ y : I → K, (∀ i ∉ G, y i = 0) ∧
    ∀ x, words a η x * y - (f ⬝ᵥ x) • q ∈ a.toCoefficients.gamma.range

def singleLift (a : Square K I) (η f : V K) (q : I → K) : Prop :=
  ∃ C, ∀ i ∉ axis a η f, (a.toCoefficients.gamma C + q) i = 0

theorem supportedLift.single (lift : supportedLift a η f G q) (fn : f ≠ 0)
    (test : ∀ x, f ⬝ᵥ x = 0 → ∀ y, (∀ i ∉ G, y i = 0) → ∀ C,
      words a η x * y = a.toCoefficients.gamma C → C = 0) :
    singleLift a η f q := by
  obtain ⟨y,hy,eq⟩ := lift
  have van (x) (fx : f ⬝ᵥ x = 0) : words a η x * y = 0 := by
    obtain ⟨C,hC⟩ := eq x
    rw [fx,zero_smul,sub_zero] at hC
    rw [← hC,test _ fx _ hy _ hC.symm,map_zero]
  obtain ⟨p,hp⟩ := exists_dotProduct_eq_one _ fn
  obtain ⟨C,hC⟩ := eq p
  rw [dotProduct_comm f p,hp,one_smul] at hC
  refine ⟨C,?_⟩
  intro i hi
  obtain ⟨x,xn,off⟩ := separate_row _ _
    (show pts a η i ∉ Submodule.span K {f} from hi)
  have fx := off _ (Submodule.mem_span_singleton_self _)
  have wi : words a η x i ≠ 0 := by rw [words_apply,dotProduct_comm];exact xn
  have yi := (mul_eq_zero.mp (show words a η x i * y i = 0 from congrFun (van x fx) i)).resolve_left wi
  rw [hC,sub_add_cancel,Pi.mul_apply,yi,mul_zero]

theorem impossible_two [Infinite K] (rect : RectBound K 3 33) (p : Prepared a η)
    (hr : Fintype.card I = 39) (out : q ∉ a.toCoefficients.gamma.range)
    (fn : f ≠ 0) (notin : g ∉ Submodule.span K {f})
    (lf : singleLift a η f q) (lg : singleLift a η g q) : False := by
  obtain ⟨C,hC⟩ := lf
  obtain ⟨D,hD⟩ := lg
  let L := axis a η f ∪ axis a η g
  have test : C-D ∈ a.toCoefficients.supportedTests L := by
    apply (Coefficients.mem_supportedTests _ _ _).mpr
    intro i hi
    rw [map_sub,Pi.sub_apply,sub_eq_zero]
    exact add_right_cancel ((show a.toCoefficients.gamma C i + q i = 0 from
      hC i (fun h => hi (Or.inl h))).trans (hD i (fun h => hi (Or.inr h))).symm)
  have small : finrank K (Submodule.span K (a.U '' L)) ≤ 4 := by
    unfold L
    rw [Set.image_union,Submodule.span_union]
    have h := Submodule.finrank_sup_add_finrank_inf_eq
      (Submodule.span K (a.U '' axis a η f)) (Submodule.span K (a.U '' axis a η g))
    have := axis_dim rect p hr f
    have := axis_dim rect p hr g
    omega
  have e := sub_eq_zero.mp (test_big rect p hr small test)
  have zero : a.toCoefficients.gamma C + q = 0 := by
    funext i
    by_cases h : i ∈ axis a η f
    · rw [e]
      apply hD
      intro k
      have eq := Submodule.eq_of_le_of_finrank_le
        ((Submodule.span_singleton_le_iff_mem (pts a η i) (Submodule.span K {f})).mpr h)
        (by rw [finrank_span_singleton (pts_nonzero p i),finrank_span_singleton fn])
      have gn : g ≠ 0 := fun z => notin (by rw [z];exact Submodule.zero_mem _)
      have ee := Submodule.eq_of_le_of_finrank_le
        ((Submodule.span_singleton_le_iff_mem (pts a η i) (Submodule.span K {g})).mpr k)
        (by rw [finrank_span_singleton (pts_nonzero p i),finrank_span_singleton gn])
      exact notin (eq.le (ee.ge (Submodule.mem_span_singleton_self _)))
    exact hC i h
  exact out ⟨-C,by rw [map_neg,neg_eq_iff_add_eq_zero.mpr zero]⟩

abbrev directed (a : Square K I) (η : V K) (H : Submodule K (V K)) := {i | pts a η i ∈ H}

theorem test_two [Infinite K] (rect : RectBound K 3 33) (p : Prepared a η)
    (hr : Fintype.card I = 39) (out : q ∉ a.toCoefficients.gamma.range)
    (high : 2 ≤ finrank K H)
    (lit : ∀ f ∈ H, supportedLift a η f (directed a η H) q) :
    2 ≤ finrank K (a.toCoefficients.supportedTests (directed a η H)) := by
  let G := directed a η H
  let X := a.toCoefficients.supportedTests G
  have on {x : V K} {y : I → K} {C : M4 K}
      (hy : ∀ i ∉ G, y i = 0) (eq : words a η x * y = a.toCoefficients.gamma C) : C ∈ X := by
    apply (Coefficients.mem_supportedTests _ _ _).mpr
    intro i hi
    rw [← eq,Pi.mul_apply,hy i hi,mul_zero]
  by_contra! low
  change finrank K X < 2 at low
  by_cases empty : X = ⊥
  · have hit (f) (hf : f ∈ H) (fn : f ≠ 0) : singleLift a η f q :=
      (lit f hf).single fn fun _ _ _ hy _ h => empty.le (on hy h)
    obtain ⟨f,hf,fn⟩ := H.ne_bot_iff.mp (Submodule.one_le_finrank_iff.mp (by omega))
    have no : ¬ H ≤ Submodule.span K {f} := by
      intro inc
      have e := high.trans (Submodule.finrank_mono inc)
      rw [finrank_span_singleton fn] at e
      contradiction
    obtain ⟨g,hg,outg⟩ := Set.not_subset.mp no
    exact impossible_two rect p hr out fn outg (hit _ hf fn)
      (hit _ hg (fun e => outg (by rw [e];exact Submodule.zero_mem _)))
  obtain ⟨B,hB,bn⟩ := X.ne_bot_iff.mp empty
  have eq := Submodule.eq_of_le_of_finrank_le
    ((Submodule.span_singleton_le_iff_mem _ _).mpr hB)
    (by rw [finrank_span_singleton bn];exact Nat.le_of_lt_succ low)
  have hit (i) (hi : a.toCoefficients.gamma B i ≠ 0) : singleLift a η (pts a η i) q := by
    have m : i ∈ G := by_contra (fun h => hi ((Coefficients.mem_supportedTests _ _ _).mp hB i h))
    apply (lit _ m).single (pts_nonzero p i)
    intro x hx y hy C hc
    obtain ⟨t,rfl⟩ := Submodule.mem_span_singleton.mp (eq.ge (on hy hc))
    have z := congrFun hc i
    rw [Pi.mul_apply,words_apply,dotProduct_comm,hx,zero_mul,map_smul,Pi.smul_apply,
      smul_eq_mul] at z
    rw [(mul_eq_zero.mp z.symm).resolve_right hi,zero_smul]
  have gn : a.toCoefficients.gamma B ≠ 0 :=
    fun e => bn (a.gamma_injective (e.trans (map_zero _).symm))
  obtain ⟨i,hi⟩ := Function.ne_iff.mp gn
  have no : ∃ j, a.toCoefficients.gamma B j ≠ 0 ∧ j ∉ axis a η (pts a η i) := by
    by_contra! bad
    have test : B ∈ a.toCoefficients.supportedTests (axis a η (pts a η i)) :=
      (Coefficients.mem_supportedTests _ _ _).mpr (fun j hj => by_contra (fun h => hj (bad j h)))
    exact bn (test_big rect p hr ((axis_dim rect p hr _).trans (by decide)) test)
  obtain ⟨j,hj,outj⟩ := no
  exact impossible_two rect p hr out (pts_nonzero p i) outj (hit i hi) (hit j hj)

theorem no_plane_lifts [Infinite K] (rect : RectBound K 3 33) (D : Data a η S 3)
    (out : q ∉ a.toCoefficients.gamma.range) (dim : finrank K H = 2)
    (lit : ∀ f ∈ H, supportedLift a η f (directed a η H) q) : False := by
  have sub : evaluated a η (directed a η H) ≤ H :=
    Submodule.span_le.mpr (by rintro _ ⟨i,hi,rfl⟩; exact hi)
  have low := Four.supported_one rect D.win.prep.hn D.size D.max
    ((Submodule.finrank_mono sub).trans_eq dim)
  exact (by decide : ¬ (2:ℕ) ≤ 1) ((test_two rect D.win.prep D.size out dim.ge lit).trans low)

end
end Length39.Three

#print axioms Length39.Three.no_plane_lifts

