module

public import RestoreLine40

@[expose] public section

/-! With a supported column direction, a two-dimensional evaluation forces either a common column plane or proportionality modulo the supported line. -/
namespace Length39.Four
open Matrix Module MMRank Projection44 Rank38 Square39 Moving39 Rank344 Five39 High39
open High39.Last High39.Growth
noncomputable section
variable {K I : Type*} [Field K] [Fintype I]
variable {a : Square K I} {η : V K} {S : Set (V K)} {f g r s v : V K}


variable {G : Set I}

theorem bounded_eval (mx : Maximal a η) (d : finrank K (evaluated a η G) ≤ 2)
    (x : V K) : finrank K (evaluated a x G) ≤ 2 := by
  rw [← group_range] at d ⊢
  exact (mx _ _).trans d

theorem group_small [Infinite K] (hn : a.toCoefficients.NonzeroTerms)
    (hr : Fintype.card I = 39) (mx : Maximal a η) (d : finrank K (evaluated a η G) ≤ 2) :
    finrank K (groupCore a G) ≤ 1 := by
  by_contra! big
  have high : finrank K (groupCore a G) ≤ 2 := by
    obtain ⟨x,hx⟩ := exists_ne (0 : V K)
    exact (Submodule.finrank_mono (core_le a _ hx G)).trans (bounded_eval mx d x)
  have two : finrank K (groupCore a G) = 2 := by omega
  have cols : ∀ i ∈ G, (a.U i).transpose ∈ matricesInto (S:=Fin 4) (groupCore a G) := by
    intro i hi
    apply (mem_matricesInto _ _).mpr
    rintro _ ⟨y,rfl⟩
    rw [vecMulLinear_apply,vecMul_transpose]
    by_cases yz : y = 0
    · rw [yz,mulVec_zero];exact Submodule.zero_mem _
    have eq := Submodule.eq_of_le_of_finrank_le (core_le a _ yz G) ((bounded_eval mx d y).trans two.ge)
    exact eq.ge (Submodule.subset_span ⟨i,hi,rfl⟩)
  have bound := Length39.plane_count a hn hr.le G (groupCore a G) two cols
  have width := a.finrank_span_coefficients_le_ncard G
  have le := Submodule.finrank_mono
    (matricesColumns_le_of_le_core (Submodule.span K (a.U '' G)) (groupCore a G) le_rfl)
  rw [LinearEquiv.finrank_map_eq,finrank_matricesInto,Fintype.card_fin] at le
  omega

theorem split_columns [Infinite K] (rect : RectBound K 3 33) (hn : a.toCoefficients.NonzeroTerms)
    (hr : Fintype.card I = 39) (mx : Maximal a η) (d : finrank K (evaluated a η G) ≤ 2)
    (dc : finrank K (groupCore a G) = 1) (large : 8 ≤ G.ncard) :
    G.ncard ≤ 6 + finrank K (a.toCoefficients.supportedTests G) := by
  classical
  let L := groupCore a G
  have ex : ∃ k ∈ G, ∃ x : V K, a.U k *ᵥ x ∉ L := by
    by_contra! all
    have small := line_two a rect hn hr.le G L dc (by
      intro i hi
      apply (mem_matricesInto _ _).mpr
      rintro _ ⟨y,rfl⟩
      rw [vecMulLinear_apply,vecMul_transpose]
      exact all i hi y)
    omega
  obtain ⟨k,hk,x,out⟩ := ex
  let X := a.U k
  obtain ⟨u,nz,zero⟩ := separate_row L _ out
  let v := ((X *ᵥ x) ⬝ᵥ u)⁻¹ • u
  have unit : (X *ᵥ x) ⬝ᵥ v = 1 := by
    unfold v X
    rw [dotProduct_smul,smul_eq_mul,inv_mul_cancel₀ nz]
  have kill (z) (hz : z ∈ L) : z ⬝ᵥ v = 0 := by
    unfold v
    rw [dotProduct_smul,zero z hz,smul_zero]
  have fill (z y : V K) (yz : y ∈ evaluated a z G) (outside : y ∉ L) :
      L ⊔ Submodule.span K {y} = evaluated a z G := by
    have zn : z ≠ 0 := by
      rintro rfl
      have h : evaluated a 0 G ≤ L := by
        apply Submodule.span_le.mpr
        rintro _ ⟨i,hi,rfl⟩
        change a.U i *ᵥ (0 : V K) ∈ L
        rw [mulVec_zero];exact L.zero_mem
      exact outside (h yz)
    have inc := sup_le (core_le a z zn G)
      ((Submodule.span_singleton_le_iff_mem _ _).mpr yz)
    apply Submodule.eq_of_le_of_finrank_le inc
    rw [Submodule.finrank_sup_span_singleton outside,dc]
    exact bounded_eval mx d z
  let P := evaluated a x G
  have full : L ⊔ Submodule.span K {X *ᵥ x} = P :=
    fill _ _ (Submodule.subset_span ⟨k,hk,rfl⟩) out
  have dp : finrank K P = 2 := by
    rw [← full,Submodule.finrank_sup_span_singleton out,dc]
  apply restore_line rect hr G L dc X x v
  intro i hi
  let c := trace (a.U i * vecMulVec x v)
  let Y := a.U i - c • X
  have mem (z) : Y *ᵥ z ∈ evaluated a z G := by
    unfold Y
    rw [sub_mulVec,smul_mulVec]
    exact Submodule.sub_mem _ (Submodule.subset_span ⟨i,hi,rfl⟩)
      (Submodule.smul_mem _ c (Submodule.subset_span ⟨k,hk,rfl⟩))
  have base : Y *ᵥ x ∈ L := by
    obtain ⟨p,hp,y,hy,e⟩ := Submodule.mem_sup.mp (full.ge (mem x))
    obtain ⟨t,rfl⟩ := Submodule.mem_span_singleton.mp hy
    have eq := congrArg (fun w : V K => w ⬝ᵥ v) e
    change (p + t • (X *ᵥ x)) ⬝ᵥ v = (Y *ᵥ x) ⬝ᵥ v at eq
    unfold Y c at eq
    rw [sub_mulVec,smul_mulVec,sub_dotProduct,add_dotProduct,kill _ hp,
      smul_dotProduct,smul_dotProduct,unit,mul_vecMulVec,trace_vecMulVec,
      smul_eq_mul,smul_eq_mul,mul_one,mul_one,sub_self,zero_add] at eq
    rw [← e,eq,zero_smul,add_zero]
    exact hp
  have line (z : V K) (bad : Y *ᵥ z ∉ L) : evaluated a z G = P := by
    have first := fill _ _ (mem z) bad
    have bad' : Y *ᵥ (x+z) ∉ L := by
      rw [mulVec_add]
      exact fun h => bad ((Submodule.add_mem_iff_right _ base).mp h)
    have back : evaluated a (x+z) G ≤ evaluated a z G := by
      rw [← fill _ _ (mem _) bad']
      apply sup_le (le_sup_left.trans first.le)
      apply (Submodule.span_singleton_le_iff_mem _ _).mpr
      rw [mulVec_add]
      exact Submodule.add_mem _ ((le_sup_left.trans first.le) base) (mem z)
    have xmem : X *ᵥ x ∈ evaluated a z G := by
      have h : X *ᵥ (x+z) ∈ evaluated a z G := back (Submodule.subset_span ⟨k,hk,rfl⟩)
      rw [mulVec_add] at h
      exact (Submodule.add_mem_iff_left _ (show X *ᵥ z ∈ evaluated a z G from
        Submodule.subset_span ⟨k,hk,rfl⟩)).mp h
    symm
    apply Submodule.eq_of_le_of_finrank_le _ ((bounded_eval mx d z).trans dp.ge)
    rw [← full]
    exact sup_le (le_sup_left.trans first.le) ((Submodule.span_singleton_le_iff_mem _ _).mpr xmem)
  apply (mem_matricesInto _ _).mpr
  rintro _ ⟨z,rfl⟩
  rw [vecMulLinear_apply,vecMul_transpose]
  change Y *ᵥ z ∈ L
  by_contra bad
  have small := Length39.plane_count a hn hr.le G P dp (by
    intro j hj
    apply (mem_matricesInto _ _).mpr
    rintro _ ⟨b,rfl⟩
    rw [vecMulLinear_apply,vecMul_transpose]
    by_cases h : Y *ᵥ b ∈ L
    · have outside : Y *ᵥ (b+z) ∉ L := by
        rw [mulVec_add]
        exact fun hz => bad ((Submodule.add_mem_iff_right _ h).mp hz)
      have good : a.U j *ᵥ (b+z) ∈ P := (line _ outside).le (Submodule.subset_span ⟨j,hj,rfl⟩)
      rw [mulVec_add] at good
      exact (Submodule.add_mem_iff_left P (show a.U j *ᵥ z ∈ P from
        (line _ bad).le (Submodule.subset_span ⟨j,hj,rfl⟩))).mp good
    exact (line _ h).le (Submodule.subset_span ⟨j,hj,rfl⟩))
  omega

end
end Length39.Four
