module

public import Ready

@[expose] public section

/-! Replace a repeated first coefficient by the four products for one
rank-one input. Those four second coefficients are independent and
lie on a common column line. -/
namespace Rank38
open MMRank Matrix Module Projection44
noncomputable section

variable {K I : Type*} [Field K] [Fintype I]
variable (a : Square K I) (η : V K) (J : Chart K)

omit [Fintype I] in
theorem rank_one_formula (u : V K) (A B X : M4 K) :
    (∑ j : Fin 4, (trace (X*A)*trace (vecMulVec η (Pi.single j 1) * B)) •
      vecMulVec (Pi.single j 1) u) = trace (X*A) • (B * vecMulVec η u) := by
  have tr (j : Fin 4) : trace (vecMulVec η (Pi.single j 1) * B) = (B *ᵥ η) j := by
    rw [trace_mul_comm,mul_vecMulVec,trace_vecMulVec]
    simp
  simp_rw [tr,mul_vecMulVec]
  ext i j
  simp [Matrix.sum_apply,vecMulVec,Pi.single_apply,mul_assoc]

theorem multiplicity [Infinite K] (hn : a.toCoefficients.NonzeroTerms)
    (hη : η ≠ 0) (h1 : (1 : I → K) ∈ Rank344.M a η)
    (hr : Fintype.card I = 37) (G : Set I) (X : M4 K)
    (he : ∀ i ∈ G, a.U i = X) : G.ncard ≤ 3 := by
  classical
  obtain ⟨u,hu⟩ := a.exists_normalizing_row η hη h1
  have hu0 : u ≠ 0 := by
    obtain ⟨i⟩ := Fintype.card_pos_iff.mp (by omega : 0 < Fintype.card I)
    intro h
    have hh := hu i
    rw [h,zero_dotProduct] at hh
    exact zero_ne_one hh
  let A₀ := vecMulVec η u
  have unit (i : I) : trace (a.U i * A₀) = 1 :=
    (a.toCoefficients.alpha_hyperplaneInput_apply η u i).trans (hu i)
  let T := (↥Gᶜ ⊕ Fin 4)
  let inc : Fin 4 → T := Sum.inr
  let U : T → M4 K := Sum.elim (fun i => a.U i.val-X) (fun _ => X)
  let V' : T → M4 K := Sum.elim (fun i => a.V i.val) (fun j => vecMulVec η (Pi.single j 1))
  let W : T → M4 K := Sum.elim (fun i => a.W i.val) (fun j => vecMulVec (Pi.single j 1) u)
  have formula (A B : M4 K) : B*A = ∑ i, (trace (U i * A)*trace (V' i * B)) • W i := by
    let r := trace (X*A)
    let Y := A - r • A₀
    have tr (i : I) : trace (a.U i * Y) = trace ((a.U i-X)*A) := by
      rw [show Y = A - r • A₀ from rfl,Matrix.mul_sub,Matrix.mul_smul,trace_sub,
        trace_smul,unit,smul_eq_mul,mul_one,Matrix.sub_mul,trace_sub]
    have small : B*Y =
        ∑ i : ↥Gᶜ, (trace ((a.U i.val-X)*A)*trace (a.V i.val * B)) • a.W i.val := by
      rw [a.exact_formula]
      simp only [Coefficients.evaluate,tr]
      apply Finset.sum_congr_set Gᶜ _ _ (fun _ _ => rfl)
      intro i hi
      have hh : i ∈ G := by simpa using hi
      simp [he i hh]
    rw [Fintype.sum_sum_type]
    change B*A = (∑ i : ↥Gᶜ, (trace ((a.U i.val-X)*A)*trace (a.V i.val * B)) • a.W i.val) +
      (∑ j : Fin 4, (trace (X*A)*trace (vecMulVec η (Pi.single j 1) * B)) •
        vecMulVec (Pi.single j 1) u)
    rw [← small,rank_one_formula,show Y = A-r • A₀ from rfl,Matrix.mul_sub,Matrix.mul_smul]
    exact (sub_add_cancel _ _).symm
  let b : Square K T := ⟨⟨U,V',W⟩,formula⟩
  let L := Submodule.span K {η}
  have hL : finrank K L = 1 := finrank_span_singleton hη
  have hin : Function.Injective inc := Sum.inr_injective
  have hl : LinearIndepOn K b.rotate.U (Set.range inc) := by
    apply (linearIndepOn_range_iff hin _).mpr
    apply Fintype.linearIndependent_iff.mpr
    intro c hc j
    obtain ⟨q,hq⟩ := Function.ne_iff.mp hη
    change (∑ j : Fin 4, c j • vecMulVec η (Pi.single j 1)) = 0 at hc
    have h := congrArg (fun A : M4 K => A q j) hc
    simp [Matrix.sum_apply,vecMulVec,Pi.single_apply] at h
    exact h.resolve_right hq
  have cols : ∀ i ∈ Set.range inc,
      (b.rotate.U i).transpose ∈ matricesInto (S := Fin 4) L := by
    rintro _ ⟨j,rfl⟩
    apply (mem_matricesInto _ _).mpr
    rintro _ ⟨v,rfl⟩
    change v ᵥ* (vecMulVec η (Pi.single j 1)).transpose ∈ L
    rw [vecMul_transpose,vecMulVec_mulVec,op_smul_eq_smul]
    exact L.smul_mem _ (Submodule.subset_span (Set.mem_singleton η))
  have vn : ∀ i, b.rotate.V i ≠ 0 := by
    rintro (i|j)
    · exact (hn i.val).2.2
    · apply mt (outerProduct_eq_zero_iff _ _).mp
      exact not_or.mpr ⟨by simp,hu0⟩
  have low := external b.rotate L (Set.range inc) cols hL (r := 31) at_three
  have high := independent_test_dim b.rotate vn L (Set.range inc) cols hl
  rw [hL] at high
  have hcard : Fintype.card T = Gᶜ.ncard + 4 := by
    unfold T
    rw [Fintype.card_sum,Set.fintypeCard_eq_ncard,Fintype.card_fin]
  rw [Set.ncard_range_of_injective hin,Nat.card_eq_fintype_card,Fintype.card_fin,hcard] at low
  have hg := G.ncard_add_ncard_compl
  rw [Nat.card_eq_fintype_card,hr] at hg
  omega

theorem plane_missing [Infinite K] (R : Test K) (f : V K) (rd : Ready a η J R f)
    (hr : Fintype.card I = 37) (G : Set I)
    (same : ∀ i ∈ G, ∀ j ∈ G, ∀ m ∈ M3 a η J, m i = m j) :
    G.ncard ≤ 3 := by
  classical
  have eq (i) (hi : i ∈ G) (j) (hj : j ∈ G) : pts a η i = pts a η j := by
    have hp : evaluated a η {i,j} ≠ ⊤ := by
      intro ht
      have hle := finrank_span_le_card (R := K) ((pts a η) '' ({i,j} : Set I))
      rw [Set.toFinset_card,Set.fintypeCard_eq_ncard] at hle
      have cap := hle.trans ((Set.ncard_image_le (f := pts a η) (s := {i,j})).trans
        (Set.ncard_insert_le i {j}))
      change finrank K (evaluated a η {i,j}) ≤ ({j} : Set I).ncard + 1 at cap
      rw [ht,finrank_top,Module.finrank_fintype_fun_eq_card,Fintype.card_fin,Set.ncard_singleton] at cap
      contradiction
    have he : J *ᵥ pts a η i = J *ᵥ pts a η j := by
      funext k
      have hd := same i hi j hj (word a η J (Pi.single k 1)) ⟨_,rfl⟩
      rw [value,value,← dotProduct_mulVec,← dotProduct_mulVec,
        single_dotProduct,single_dotProduct,one_mul,one_mul] at hd
      exact hd
    let x : evaluated a η {i,j} := ⟨pts a η i,Submodule.subset_span ⟨i,by simp,rfl⟩⟩
    let y : evaluated a η {i,j} := ⟨pts a η j,Submodule.subset_span ⟨j,by simp,rfl⟩⟩
    have hxy : x = y := rd.core.hg _ hp he
    exact congrArg Subtype.val hxy
  rcases G.eq_empty_or_nonempty with rfl | ⟨i,hi⟩
  · simp
  by_cases all : ∀ j ∈ G, a.U j = a.U i
  · exact multiplicity a η rd.nonzero rd.core.hη (M_sub _ _ _ rd.core.h1) hr G _ all
  push Not at all
  obtain ⟨j,hj,hne⟩ := all
  obtain ⟨u,hu⟩ := a.exists_normalizing_row η rd.core.hη (M_sub _ _ _ rd.core.h1)
  have hp : pts a η i ≠ 0 := by
    intro h
    have h' := hu i
    rw [show a.U i *ᵥ η = 0 from h,dotProduct_zero] at h'
    exact zero_ne_one h'
  let L := Submodule.span K {pts a η i}
  have col (k) (hk : k ∈ G) (hne : a.U k ≠ a.U i) :
      (a.U k).transpose ∈ matricesInto (S := Fin 4) L ∧
      (a.U i).transpose ∈ matricesInto (S := Fin 4) L := by
    have h := eq k hk i hi
    have pair := rd.hdir k i (by
      intro r s
      rw [show a.U k *ᵥ η = a.U i *ᵥ η from h,mul_comm])
    exact common_columns _ _ η _ hp h rfl hne pair
  have cols : ∀ k ∈ G, (a.U k).transpose ∈ matricesInto (S := Fin 4) L := by
    intro k hk
    by_cases he : a.U k = a.U i
    · rw [he]; exact (col j hj hne).2
    exact (col k hk he).1
  exact (line_count a rd.nonzero hr.le G L (finrank_span_singleton hp) cols).trans (by decide)

end
end Rank38
