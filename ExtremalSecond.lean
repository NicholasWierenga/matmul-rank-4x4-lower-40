module

public import SecondGrowth

@[expose] public section

/-! At the dimension limit, the products with the second conductor
fill all maps killing the proposed common line. At most two labels
can then be missing. -/
namespace Rank38
open MMRank Matrix Module Projection44
noncomputable section

variable {K I : Type*} [Field K] [Fintype I]
variable (a : Square K I) (η : V K) (J : Chart K)

def smallRows (L : Submodule K (V K)) :
    Submodule K (V K →ₗ[K] coordinateHyperplane η) :=
  ⨅ v : L, (LinearMap.applyₗ v.val).ker

omit [Fintype I] in
theorem smallRows_dim (hη : η ≠ 0) (L : Submodule K (V K)) :
    finrank K (smallRows η L) ≤ (4-finrank K L)*3 := by
  let W := smallRows η L
  let _ : AddCommGroup W := Submodule.addCommGroup (R := K)
    (M := V K →ₗ[K] coordinateHyperplane η) W
  have kill (T : W) : L ≤ T.val.ker :=
    fun v hv => (Submodule.mem_iInf _).mp T.property ⟨v,hv⟩
  have cap := finrank_le_annihilator_capacity (K := K) (V := V K)
    (W := ↥(coordinateHyperplane η)) (Z := ↥W)
    L ⊤ W.subtype W.subtype_injective (fun _ => le_top) kill
  have hF : finrank K (coordinateHyperplane η) = 3 := by
    have h := hyper_dim η hη
    omega
  rw [finrank_top,hF,show finrank K (V K) = 4 by simp [V]] at cap
  exact cap

abbrev smallCode (L : Submodule K (V K)) :=
  (smallRows η L).map (a.betaOnLinearInto (coordinateHyperplane η))

theorem covered (L : Submodule K (V K))
    (fixed : ∀ u : P3 K, L ≤ Rank344.blocked (family a η J) u) :
    M3 a η J * Z3 a η J ≤ smallCode a η L := by
  apply Submodule.mul_le.mpr
  rintro _ ⟨u,rfl⟩ z hz
  let t : Z3 a η J := ⟨z,hz⟩
  refine ⟨family a η J t u,?_,?_⟩
  · change family a η J t u ∈ smallRows η L
    rw [smallRows,Submodule.mem_iInf]
    intro v
    exact Rank344.mem_blocked.mp (fixed u v.property) t
  · have ex : (coordinateHyperplane η).subtype.comp (family a η J t u) =
        rowLinearEquiv (second a η J t u) := by rw [rowLinearEquiv_apply]; rfl
    change a.toCoefficients.beta (rowLinearEquiv.symm
      ((coordinateHyperplane η).subtype.comp (family a η J t u))) = _
    rw [ex,LinearEquiv.symm_apply_apply]
    exact beta_second a η J t u

theorem test_mem (L : Submodule K (V K)) (x y : V K)
    (hx : x ∈ coordinateOrthogonal L) (hy : y ∈ coordinateHyperplane η) :
    a.toCoefficients.beta (vecMulVec x y) ∈ smallCode a η L := by
  let T := (vecMulVec x y).vecMulLinear
  have into (v : V K) : T v ∈ coordinateHyperplane η := by
    change v ᵥ* vecMulVec x y ∈ _
    rw [vecMul_vecMulVec]
    exact Submodule.smul_mem _ _ hy
  let R := T.codRestrict _ into
  refine ⟨R,?_,?_⟩
  · change R ∈ smallRows η L
    rw [smallRows,Submodule.mem_iInf]
    intro v
    apply LinearMap.mem_ker.mpr
    apply Subtype.ext
    change v.val ᵥ* vecMulVec x y = 0
    rw [vecMul_vecMulVec,show v.val ⬝ᵥ x = 0 from hx _ v.property,zero_smul]
  · have e : (coordinateHyperplane η).subtype.comp R = rowLinearEquiv (vecMulVec x y) := by
      rw [rowLinearEquiv_apply]; rfl
    change a.toCoefficients.beta (rowLinearEquiv.symm ((coordinateHyperplane η).subtype.comp R)) = _
    rw [e,LinearEquiv.symm_apply_apply]

theorem missing_rows (hη : η ≠ 0) (hreg : regular a η)
    (L : Submodule K (V K)) (hL : finrank K L ≤ 2)
    (i : I) (missing : ¬active (smallCode a η L) i) :
    a.V i ∈ matricesInto (S := Fin 4) L := by
  let H := coordinateHyperplane η
  let R := coordinateOrthogonal H
  have hR : finrank K R = 1 := by
    have h := hyper_dim η hη
    rw [show R = coordinateOrthogonal (coordinateHyperplane η) from rfl,
      finrank_coordinateOrthogonal,Fintype.card_fin]
    omega
  have he : R = Submodule.span K {η} := by
    symm
    apply Submodule.eq_of_le_of_finrank_le
    · rw [Submodule.span_singleton_le_iff_mem]
      intro v hv
      change v ⬝ᵥ η = 0
      rw [dotProduct_comm]
      exact hv
    · rw [hR,finrank_span_singleton hη]
  have sub : (coordinateOrthogonal L).map (a.V i).mulVecLin ≤ R := by
    rintro _ ⟨x,hx,rfl⟩ y hy
    have hb : a.toCoefficients.beta (vecMulVec x y) i = 0 :=
      by_contra (fun h => missing ⟨_,test_mem a η L x y hx hy,h⟩)
    change a.rotate.toCoefficients.alpha (hyperplaneInput x y).val i = 0 at hb
    rw [Coefficients.alpha_hyperplaneInput_apply] at hb
    exact hb
  have no : η ∉ (a.V i).mulVecLin.range := by
    intro h
    have hi := Submodule.finrank_mono sub
    have inj : Function.Injective ((a.V i).mulVecLin.domRestrict (coordinateOrthogonal L)) :=
      fun _ _ he => Subtype.ext (hreg i h he)
    rw [← LinearMap.range_domRestrict,
      LinearMap.finrank_range_of_inj inj,
      finrank_coordinateOrthogonal,Fintype.card_fin,hR] at hi
    exact (by decide : ¬ 4 - 2 ≤ 1) ((Nat.sub_le_sub_left hL 4).trans hi)
  apply (mem_matricesInto _ _).mpr
  rintro _ ⟨v,rfl⟩
  rw [← coordinateOrthogonal_involutive L]
  intro x hx
  have mem : a.V i *ᵥ x ∈ R := sub ⟨x,hx,rfl⟩
  rw [he,Submodule.mem_span_singleton] at mem
  obtain ⟨c,hc⟩ := mem
  have c0 : c = 0 := by
    by_contra h
    apply no
    apply (Submodule.smul_mem_iff _ h).mp
    rw [hc]
    exact ⟨x,rfl⟩
  change x ⬝ᵥ (v ᵥ* a.V i) = 0
  rw [dotProduct_comm,← dotProduct_mulVec,← hc,c0,zero_smul,dotProduct_zero]

def robust : Prop :=
  ∀ G : Set I, (Gᶜ : Set I).ncard ≤ 2 →
    ∃ A ⊆ G, A.ncard ≤ 6 ∧ detects (evaluatedAt a η J) A

theorem impossible_extreme [Infinite K] (hn : a.toCoefficients.NonzeroTerms)
    (R : Test K) (fr : Frame a η J R) (hr : Fintype.card I = 37)
    (good : robust a η J) (L : Submodule K (V K)) (hL : finrank K L ≤ 1)
    (fixed : ∀ u, L ≤ Rank344.blocked (family a η J) u)
    (z : finrank K (Z3 a η J) + 2 = (4-finrank K L)*3) : False := by
  have cap := (Submodule.finrank_map_le (a.betaOnLinearInto (coordinateHyperplane η))
    (smallRows η L)).trans (smallRows_dim η fr.hη L)
  change finrank K (smallCode a η L) ≤ (4-finrank K L)*3 at cap
  have cov := covered a η J L fixed
  have hi := word_injective a η J fr.hη (rows_inj J R fr.hR)
  have hm : finrank K (M3 a η J) = 3 := by
    rw [M3,LinearMap.finrank_range_of_inj hi]
    simp [P3]
  have hZ : 2 ≤ finrank K (Z3 a η J) := by omega
  have nze : ∀ m ∈ M3 a η J, ∀ y ∈ M3 a η J * Z3 a η J, m*y = 0 → m = 0 ∨ y = 0 :=
    fun _ hx _ hy => fr.hnz _ (M_sub a η J hx) _ (mul_conductor_le _ _ hy)
  have le : Z3 a η J ≤ M3 a η J * Z3 a η J := le_mul_of_one_mem _ _ fr.h1
  have nz := fun m hm y (hy : y ∈ Z3 a η J) => nze m hm y (le hy)
  have h := coordinate_product_growth_of_noZeroDivisors _ _
    (Submodule.one_le_finrank_iff.mp (by omega : 1 ≤ finrank K (M3 a η J)))
    (Submodule.one_le_finrank_iff.mp (by omega : 1 ≤ finrank K (Z3 a η J))) nz
  have eq := Submodule.eq_of_le_of_finrank_le cov (by omega)
  let G := {i | active (Z3 a η J) i}
  have rows : ∀ i ∈ Gᶜ, a.V i ∈ matricesInto (S := Fin 4) L := by
    intro i hi
    apply missing_rows a η fr.hη fr.hreg L (by omega) i
    rw [← eq]
    rintro ⟨w,hw,hw0⟩
    have sub : M3 a η J * Z3 a η J ≤ (LinearMap.proj i : (I → K) →ₗ[K] K).ker := by
      apply Submodule.mul_le.mpr
      intro x _ y hy
      change x i * y i = 0
      rw [show y i = 0 from by_contra (fun h => hi ⟨y,hy,h⟩),mul_zero]
    exact hw0 (sub hw)
  have miss : (Gᶜ : Set I).ncard ≤ 2 := by
    by_cases h0 : finrank K L = 0
    · have hg : Gᶜ = (∅ : Set I) := by
        apply Set.eq_empty_of_forall_notMem
        intro i hi
        have hz := (mem_matricesInto L _).mp (rows i hi)
        rw [Submodule.finrank_eq_zero.mp h0] at hz
        exact (hn i).2.1 (rowLinearEquiv.injective (by
          rw [rowLinearEquiv_apply,map_zero]; exact LinearMap.range_eq_bot.mp (le_bot_iff.mp hz)))
      rw [hg,Set.ncard_empty]; decide
    exact row_count a hn hr.le _ L (by omega) rows
  obtain ⟨A,hA,ha,off⟩ := good G miss
  have hv (u : P3 K) (i : I) : word a η J u i = u ⬝ᵥ evaluatedAt a η J i := by
    rw [value,evaluatedAt,dotProduct_mulVec u J]
  have grow := strict_second _ _ ha off _ hi hv fr.h1 (Z3 a η J) hZ
    (fun _ h => hA h) nz nze
  change finrank K (Z3 a η J) + 3 ≤ finrank K (M3 a η J * Z3 a η J) at grow
  rw [eq] at grow
  omega

theorem at_most_six [IsAlgClosed K] (hn : a.toCoefficients.NonzeroTerms)
    (R : Test K) (fr : Frame a η J R) (hr : Fintype.card I = 37)
    (good : robust a η J) : finrank K (Z3 a η J) ≤ 6 := by
  rcases top_cases a η J hn R fr hr with h|⟨h,_,L,hl,hb⟩|h
  · exact h
  · exact (impossible_extreme a η J hn R fr hr good L hl.le hb (by rw [h,hl])).elim
  · exact (impossible_extreme a η J hn R fr hr good ⊥ (by rw [finrank_bot]; decide)
      (fun _ => bot_le) (by rw [h,finrank_bot])).elim

end
end Rank38
