module

public import Projected

@[expose] public section

/-! Choose the quotient so that a previously normalized word remains normalized.
The center can avoid every proper evaluated span at once, as none of these spans
contains the kernel of the normalizing row. -/
namespace Projection44
open MMRank Matrix Module
noncomputable section

variable {K I : Type*} [Field K] [Fintype I]
variable (a : Square K I) (η : V K) (J : Chart K)

abbrev evaluated (G : Set I) :=
  Submodule.span K ((fun i => a.U i *ᵥ η) '' G)

def Generic : Prop :=
  ∀ G, evaluated a η G ≠ ⊤ →
    Function.Injective (J.mulVecLin.domRestrict (evaluated a η G))

theorem value (u : P3 K) (i : I) :
    word a η J u i = (u ᵥ* J) ⬝ᵥ (a.U i *ᵥ η) :=
  a.toCoefficients.alpha_hyperplaneInput_apply η _ i

omit [Fintype I] in
theorem hyper_dim {n : ℕ} (x : Fin n → K) (hx : x ≠ 0) :
    finrank K (coordinateHyperplane x) + 1 = n := by
  simpa only [Fintype.card_fin] using finrank_coordinateHyperplane_add_one x hx

omit [Fintype I] in
theorem rows_inj (R : Matrix (Fin 4) (Fin 3) K) (hR : J*R=1) :
    Function.Injective J.vecMulLinear := by
  intro x y h
  have h' := congrArg (fun v => v ᵥ* R) h
  simpa only [Matrix.vecMulLinear_apply,vecMul_vecMul,hR,vecMul_one] using h'

omit [Fintype I] in
theorem chart_of_line (f : V K) (hf : f ≠ 0) :
    ∃ J : Chart K, ∃ R : Matrix (Fin 4) (Fin 3) K,
      J*R=1 ∧ J.mulVecLin.ker = Submodule.span K {f} ∧
      J.vecMulLinear.range = coordinateHyperplane f := by
  let F := Submodule.span K {f}
  have he : finrank K ((V K) ⧸ F) = 3 := by
    rw [Submodule.finrank_quotient,show finrank K F = 1 from finrank_span_singleton hf]
    simp [V]
  have ht := exists_quotient_matrix_chart F
  rw [he] at ht
  obtain ⟨D,C,hCD,hF⟩ := ht
  let A := D.transpose
  let R := C.transpose
  have hR : A*R=1 := by rw [← Matrix.transpose_mul,hCD,Matrix.transpose_one]
  have hker : F ≤ A.mulVecLin.ker := by
    intro v hv
    change A *ᵥ v = 0
    rw [mulVec_transpose]
    exact hF hv
  have hs : Function.Surjective A.mulVecLin := by
    intro y
    refine ⟨R *ᵥ y,?_⟩
    change A *ᵥ (R *ᵥ y) = y
    rw [mulVec_mulVec,hR,one_mulVec]
  have hd := A.mulVecLin.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr hs,finrank_top] at hd
  simp only [Module.finrank_fintype_fun_eq_card,Fintype.card_fin] at hd
  change 3 + finrank K A.mulVecLin.ker = 4 at hd
  have eq : F = A.mulVecLin.ker := by
    apply Submodule.eq_of_le_of_finrank_le hker
    rw [show finrank K F = 1 from finrank_span_singleton hf]
    exact Nat.le_of_add_le_add_left (a := 3) hd.le
  refine ⟨A,R,hR,eq.symm,?_⟩
  apply Submodule.eq_of_le_of_finrank_le
  · rintro _ ⟨v,rfl⟩
    have hz : A *ᵥ f = 0 := hker (Submodule.subset_span (Set.mem_singleton f))
    change f ⬝ᵥ (v ᵥ* A) = 0
    rw [dotProduct_comm,← dotProduct_mulVec,hz,dotProduct_zero]
  · rw [LinearMap.finrank_range_of_inj (rows_inj A R hR)]
    have dim := hyper_dim f hf
    simp only [Module.finrank_fintype_fun_eq_card,Fintype.card_fin]
    omega

theorem avoid [Infinite K] (x : V K) (hx : x ≠ 0)
    (hn : ∀ i, x ⬝ᵥ (a.U i *ᵥ η) = 1) :
    ∃ f : V K, f ≠ 0 ∧ f ∈ coordinateHyperplane x ∧
      ∀ G, evaluated a η G ≠ ⊤ → f ∉ evaluated a η G := by
  classical
  let H := coordinateHyperplane x
  have dim : finrank K H = 3 := by
    have h : finrank K H + 1 = 4 := hyper_dim x hx
    omega
  let _ : Nontrivial H := Module.nontrivial_of_finrank_pos (by rw [dim]; decide)
  let F : Set I → Submodule K H := fun G =>
    if evaluated a η G = ⊤ then ⊥ else (evaluated a η G).comap H.subtype
  have proper : ∀ G, F G ≠ ⊤ := by
    intro G
    dsimp only [F]
    split
    · exact bot_ne_top
    next hg =>
      intro ht
      have hle : H ≤ evaluated a η G := by
        intro v hv
        have hm : (⟨v,hv⟩ : H) ∈ (evaluated a η G).comap H.subtype := by rw [ht]; trivial
        exact hm
      have he : H = evaluated a η G := by
        apply Submodule.eq_of_le_of_finrank_le hle
        have hb := Submodule.finrank_lt hg
        simp only [Module.finrank_fintype_fun_eq_card,Fintype.card_fin] at hb
        omega
      rcases G.eq_empty_or_nonempty with rfl | ⟨i,hi⟩
      · simp [evaluated] at he
        rw [he,finrank_bot] at dim
        contradiction
      · have hm : a.U i *ᵥ η ∈ H := by
          rw [he]
          exact Submodule.subset_span ⟨i,hi,rfl⟩
        have hz : x ⬝ᵥ (a.U i *ᵥ η) = 0 := hm
        exact one_ne_zero ((hn i).symm.trans hz)
  obtain ⟨f,hf⟩ := Submodule.exists_forall_notMem_of_forall_ne_top F proper
  have hf0 : f.val ≠ 0 := by
    intro hz
    have he : f = 0 := Subtype.ext hz
    exact hf ∅ (by rw [he]; exact Submodule.zero_mem _)
  refine ⟨f.val,hf0,f.property,?_⟩
  intro G hg hm
  apply hf G
  rw [show F G = (evaluated a η G).comap H.subtype from ite_eq_right hg]
  exact hm

theorem exists_generic [Infinite K] (hη : η ≠ 0)
    (h1 : (1 : I → K) ∈ Rank344.M a η) :
    ∃ J : Chart K, ∃ R : Matrix (Fin 4) (Fin 3) K,
      J*R=1 ∧ (1 : I → K) ∈ M3 a η J ∧ Generic a η J := by
  obtain ⟨x,hx⟩ := a.exists_normalizing_row η hη h1
  have hx0 : x ≠ 0 := by
    have hi := Rank344.lower444 a
    obtain ⟨i⟩ := Fintype.card_pos_iff.mp (by omega : 0 < Fintype.card I)
    intro h
    exact zero_ne_one ((zero_dotProduct _).symm.trans (h ▸ hx i))
  obtain ⟨f,hf,hm,hgood⟩ := avoid a η x hx0 hx
  obtain ⟨J,R,hR,hker,hr⟩ := chart_of_line f hf
  refine ⟨J,R,hR,?_,?_⟩
  · have hx' : x ∈ J.vecMulLinear.range := by
      rw [hr]
      change f ⬝ᵥ x = 0
      rw [dotProduct_comm]
      exact hm
    obtain ⟨u,hu⟩ := hx'
    refine ⟨u,?_⟩
    funext i
    rw [value,show u ᵥ* J = x from hu]
    exact hx i
  · intro G hg y z he
    have hz : y.val - z.val ∈ J.mulVecLin.ker := LinearMap.mem_ker.mpr
      (by rw [map_sub]; exact sub_eq_zero.mpr he)
    rw [hker,Submodule.mem_span_singleton] at hz
    obtain ⟨c,hc⟩ := hz
    by_cases h : c = 0
    · rw [h,zero_smul] at hc
      exact Subtype.ext (sub_eq_zero.mp hc.symm)
    · apply (hgood G hg _).elim
      apply (Submodule.smul_mem_iff _ h).mp
      rw [hc]
      exact Submodule.sub_mem _ y.property z.property

end
end Projection44
