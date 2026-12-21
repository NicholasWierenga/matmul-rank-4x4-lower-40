module

public import Generic
public import ProjectedDimension

@[expose] public section

/-! The fourth row direction yields an additional dimension loss.
On the sum of N and vD, every restricted test takes values on Kη.
The overlap with N is controlled by the full conductor.
-/
namespace Projection44
open MMRank Matrix Module
noncomputable section

variable {K I : Type*} [Field K] [Fintype I]
variable (a : Square K I) (η : V K) (J : Chart K)

def tests : (I → K) →ₗ[K] Test K →ₗ[K] V K :=
  Fintype.linearCombination K (fun i => restrictMap J (a.toCoefficients.physicalContraction η i))

theorem tests_range : (tests a η J).range = restricted a η J := by
  rw [tests,Fintype.range_linearCombination,restricted,Coefficients.physicalContractionSpan,
    Submodule.map_span]
  congr 1
  ext f
  constructor
  · rintro ⟨i,rfl⟩
    exact ⟨_,⟨⟨i,Set.mem_univ i⟩,rfl⟩,rfl⟩
  · rintro ⟨_,⟨i,rfl⟩,rfl⟩
    exact ⟨i.val,rfl⟩

theorem tests_eval (y : I → K) (x : V K) (u : P3 K) :
    tests a η J y (vecMulVec x u) =
      (∑ i, (y i * word a η J u i) • a.V i) *ᵥ x := by
  rw [tests,Fintype.linearCombination_apply,LinearMap.sum_apply,Matrix.sum_mulVec]
  apply Finset.sum_congr rfl
  intro i _
  change y i • (a.V i *ᵥ ((vecMulVec x u * J) *ᵥ (a.U i *ᵥ η))) =
    ((y i * word a η J u i) • a.V i) *ᵥ x
  rw [vecMulVec_mul,vecMulVec_mulVec,op_smul_eq_smul,mulVec_smul,
    smul_smul,smul_mulVec,value]

theorem line_eval (hη : η ≠ 0) (m : I → K) (hm : m ∈ Rank344.M a η)
    (C : M4 K) (x : V K) :
    (∑ i, (a.toCoefficients.gamma C i * m i) • a.V i) *ᵥ x ∈ Submodule.span K {η} := by
  obtain ⟨A,hA,rfl⟩ := hm
  obtain ⟨u,hu⟩ := hyperplaneInput_surjective η hη ⟨A,hA⟩
  have eq : (∑ i, (a.toCoefficients.gamma C i * a.toCoefficients.alpha A i) • a.V i) =
      A * C := (a.rotate.rotate.exact_formula C A).symm
  rw [eq,← show (hyperplaneInput η u).val = A from congrArg Subtype.val hu,
    hyperplaneInput_val,vecMulVec_mul,vecMulVec_mulVec,op_smul_eq_smul]
  exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton η))

def enlarged (m : I → K) : (M4 K × D3 a η J) →ₗ[K] (I → K) :=
  (a.toCoefficients.gamma.comp (LinearMap.fst K _ _)) +
    (LinearMap.mulLeft K m).comp ((D3 a η J).subtype.comp (LinearMap.snd K _ _))

theorem enlarged_eval (hη : η ≠ 0) (m : I → K) (hm : m ∈ Rank344.M a η)
    (C : M4 K) (d : D3 a η J) (x : V K) (u : P3 K) :
    tests a η J (enlarged a η J m (C,d)) (vecMulVec x u) ∈ Submodule.span K {η} := by
  rw [tests_eval]
  have eq (i : I) : enlarged a η J m (C,d) i * word a η J u i =
      a.toCoefficients.gamma C i * word a η J u i +
        a.toCoefficients.gamma (first a η J d u) i * m i := by
    rw [gamma_first,Pi.mul_apply]
    change (a.toCoefficients.gamma C i + m i * d.val i) * _ = _
    ring
  simp_rw [eq,add_smul]
  rw [Finset.sum_add_distrib,add_mulVec]
  exact Submodule.add_mem _ (line_eval a η hη _ (M_sub a η J ⟨u,rfl⟩) C x)
    (line_eval a η hη _ hm _ x)

theorem enlarged_cap (hη : η ≠ 0) (m : I → K) (hm : m ∈ Rank344.M a η) :
    finrank K ((tests a η J).comp (enlarged a η J m).range.subtype).range ≤ 12 := by
  classical
  have ht : ∀ f ∈ ((tests a η J).comp (enlarged a η J m).range.subtype).range,
      f.range ≤ Submodule.span K {η} := by
    rintro _ ⟨⟨_,⟨C,d⟩,rfl⟩,rfl⟩ _ ⟨T,rfl⟩
    change tests a η J (enlarged a η J m (C,d)) T ∈ _
    induction T using Matrix.induction_on with
    | h_add X Y hX hY =>
      rw [map_add]
      exact Submodule.add_mem _ hX hY
    | h_std_basis i j c =>
      have he : Matrix.single i j c = c • Matrix.single i j (1 : K) := by simp
      rw [he,map_smul,Matrix.single_eq_single_vecMulVec_single]
      exact Submodule.smul_mem _ _ (enlarged_eval a η J hη m hm C d _ _)
  have hb := Rank344.range_in_line_dim ht
  rw [finrank_span_singleton hη] at hb
  simpa only [Test,Module.finrank_matrix,Fintype.card_fin,finrank_self,Nat.mul_one] using hb

theorem fourth (hη : η ≠ 0) (hJ : Function.Injective J.vecMulLinear) :
    ∃ m ∈ Rank344.M a η, Rank344.M a η = M3 a η J ⊔ Submodule.span K {m} := by
  have hF : finrank K (coordinateHyperplane η) = 3 := by
    have h := hyper_dim η hη
    omega
  have h4 : finrank K (Rank344.M a η) = 4 := by
    rw [Rank344.M,a.finrank_alphaOn,hF,Fintype.card_fin]
  have h3 : finrank K (M3 a η J) = 3 := by
    rw [M3,LinearMap.finrank_range_of_inj (word_injective a η J hη hJ)]
    simp [P3]
  have hn : ¬Rank344.M a η ≤ M3 a η J := by
    intro he
    have h := Submodule.finrank_mono he
    rw [h3,h4] at h
    contradiction
  obtain ⟨m,hm,h0⟩ := Set.not_subset.mp hn
  refine ⟨m,hm,Eq.symm (Submodule.eq_of_le_of_finrank_le ?_ ?_)⟩
  · exact sup_le (M_sub a η J) ((Submodule.span_singleton_le_iff_mem _ _).mpr hm)
  · rw [Submodule.finrank_sup_span_singleton h0,h3,h4]

theorem enlarged_size (m : I → K)
    (he : Rank344.M a η = M3 a η J ⊔ Submodule.span K {m}) :
    16 + finrank K (D3 a η J) ≤ finrank K (enlarged a η J m).range +
      finrank K (Rank344.D a η) := by
  let F := enlarged a η J m
  let snd := (LinearMap.snd K (M4 K) (D3 a η J)).comp F.ker.subtype
  have hi : Function.Injective snd := by
    rintro ⟨⟨C,d⟩,h⟩ ⟨⟨X,e⟩,g⟩ hd
    change d = e at hd
    subst e
    apply Subtype.ext
    change (C,d) = (X,d)
    change a.toCoefficients.gamma C + m * d.val = 0 at h
    change a.toCoefficients.gamma X + m * d.val = 0 at g
    have hc := a.gamma_injective (add_right_cancel (h.trans g.symm))
    rw [hc]
  have sub : snd.range.map (D3 a η J).subtype ≤ Rank344.D a η := by
    rintro _ ⟨_,⟨⟨⟨C,d⟩,h⟩,rfl⟩,rfl⟩
    change d.val ∈ conductor a.toCoefficients.gamma.range (Rank344.M a η)
    rw [he,mem_conductor]
    intro y hy
    obtain ⟨u,hu,v,hv,rfl⟩ := Submodule.mem_sup.mp hy
    obtain ⟨c,rfl⟩ := Submodule.mem_span_singleton.mp hv
    change a.toCoefficients.gamma C + m * d.val = 0 at h
    have hm : m * d.val ∈ a.toCoefficients.gamma.range := by
      refine ⟨-C,?_⟩
      rw [map_neg]
      exact (eq_neg_of_add_eq_zero_left (add_comm _ _ |>.trans h)).symm
    rw [add_mul,smul_mul_assoc]
    exact Submodule.add_mem _ (mem_conductor.mp d.property u hu) (Submodule.smul_mem _ c hm)
  have hk := Submodule.finrank_mono sub
  rw [Submodule.finrank_map_subtype_eq,LinearMap.finrank_range_of_inj hi] at hk
  have hd := F.finrank_range_add_finrank_ker
  rw [Module.finrank_prod,show finrank K (M4 K) = 16 by simp [M4,Module.finrank_matrix]] at hd
  rw [← hd]
  exact Nat.add_le_add_left hk _

theorem extra_bound (hη : η ≠ 0) (R : Test K) (hR : J*R=1) :
    16 + finrank K (D3 a η J) + 3 * finrank K (projected a η J) ≤ Fintype.card I +
      finrank K (Rank344.D a η) := by
  obtain ⟨m,hm,he⟩ := fourth a η J hη (rows_inj J R hR)
  have ht := finrank_range_add_le_of_injective (tests a η J) (enlarged a η J m).range.subtype
    (enlarged a η J m).range.subtype_injective
  rw [tests_range,Module.finrank_fintype_fun_eq_card] at ht
  have lo := restrict_lower a η J hη R hR
  have hi := enlarged_cap a η J hη m hm
  have hd := enlarged_size a η J m he
  omega

end
end Projection44
