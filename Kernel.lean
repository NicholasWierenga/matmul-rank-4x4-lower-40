module

public import StrongerChart

@[expose] public section

/-! Projecting the first conductor families loses no dimensions. -/
namespace Projection44
open MMRank Matrix Module
noncomputable section

variable {K I : Type*} [Field K] [Fintype I]
variable (a : Square K I) (η : V K) (J : Chart K)

abbrev readV := Fintype.linearCombination K a.V
abbrev radical := conductor (readV a).ker (M3 a η J)

theorem read_prod (C A : M4 K) :
    readV a (a.toCoefficients.gamma C * a.toCoefficients.alpha A) = A*C := by
  rw [readV,Fintype.linearCombination_apply]
  exact (a.rotate.rotate.exact_formula C A).symm

theorem rad_orth : M3 a η J * radical a η J ≤ coordinateOrthogonal (B0 a η) := by
  apply (mul_conductor_le (M3 a η J) (readV a).ker).trans
  intro y hy
  apply Submodule.mem_orthogonalBilin.mpr
  rintro _ ⟨B,_,rfl⟩
  have hz := congrArg (fun X => trace (X*B)) (LinearMap.mem_ker.mp hy)
  change (∑ i, trace (a.V i * B) * y i) = 0
  simpa only [readV,Fintype.linearCombination_apply,Matrix.sum_mul,
    Matrix.smul_mul,trace_sum,trace_smul,smul_eq_mul,Matrix.zero_mul,trace_zero,mul_comm] using hz

theorem g_orth : M3 a η J * a.toCoefficients.gamma.range ≤ coordinateOrthogonal (B0 a η) := by
  apply (le_coordinateOrthogonal_mul_iff _ _ _).mp
  rw [coordinateOrthogonal_mul]
  intro w hw
  apply mem_conductor.mpr
  intro m hm
  apply Submodule.mem_orthogonalBilin.mpr
  intro y hy
  have h := a.restricted_triple_sum_eq_zero (coordinateHyperplane η) (M_sub a η J hm) hy hw
  simpa only [dotProductBilin,LinearMap.coe_mk,AddHom.coe_mk,dotProduct,Pi.mul_apply,
    mul_assoc,mul_left_comm,mul_comm] using h

theorem into_ker (hη : η ≠ 0) :
    radical a η J ⊓ a.toCoefficients.gamma.range ≤
      (mulLeftLinearMap (Fin 4) K J).ker.map a.toCoefficients.gamma := by
  classical
  rintro w ⟨hw,C,rfl⟩
  refine ⟨C,?_,rfl⟩
  have hv (u : P3 K) : u ᵥ* (J*C) = 0 := by
    have hz := LinearMap.mem_ker.mp (mem_conductor.mp hw _ ⟨u,rfl⟩)
    change readV a (word a η J u * a.toCoefficients.gamma C) = 0 at hz
    rw [mul_comm,word_spec,read_prod,vecMulVec_mul,vecMul_vecMul] at hz
    exact ((outerProduct_eq_zero_iff _ _).mp hz).resolve_left hη
  change J*C=0
  ext i j
  have he := hv (Pi.single i 1)
  rw [single_vecMul,one_smul] at he
  exact congrFun he j

theorem small_radical (hη : η ≠ 0) (R : Test K) (hR : J*R=1)
    (hnz : ∀ m ∈ Rank344.M a η, ∀ y ∈ B0 a η, m*y = 0 → m = 0 ∨ y = 0)
    (hr : Fintype.card I ≤ 37) : finrank K (radical a η J) ≤ 11 := by
  let f := mulLeftLinearMap (Fin 4) K J
  have sur : Function.Surjective f := by
    intro C
    refine ⟨R*C,?_⟩
    change J * (R*C) = C
    rw [← Matrix.mul_assoc,hR,Matrix.one_mul]
  have hk : finrank K f.ker ≤ 4 := by
    have ht := f.finrank_range_add_finrank_ker
    rw [LinearMap.range_eq_top.mpr sur,finrank_top] at ht
    simp only [Module.finrank_matrix,Fintype.card_fin,finrank_self,Nat.mul_one] at ht
    exact Nat.le_of_add_le_add_left (a := 12) ht.le
  have hi := (Submodule.finrank_mono (into_ker a η J hη)).trans
    ((Submodule.finrank_map_le _ _).trans hk)
  have horth : M3 a η J * (radical a η J ⊔ a.toCoefficients.gamma.range) ≤
      coordinateOrthogonal (B0 a η) := by
    rw [mul_le_iff_le_conductor]
    exact sup_le ((mul_le_iff_le_conductor _ _ _).mp (rad_orth a η J))
      ((mul_le_iff_le_conductor _ _ _).mp (g_orth a η J))
  have hm : finrank K (M3 a η J) = 3 := by
    rw [M3,LinearMap.finrank_range_of_inj (word_injective a η J hη (rows_inj J R hR))]
    simp [P3]
  have hb : finrank K (B0 a η) = 12 := by
    have hf : finrank K (coordinateHyperplane η) = 3 := by
      have h := hyper_dim η hη
      omega
    rw [B0,a.finrank_betaInto,hf,Fintype.card_fin]
  have hg := coordinate_product_growth_of_noZeroDivisors (M3 a η J) (B0 a η)
    (Submodule.one_le_finrank_iff.mp (by omega)) (Submodule.one_le_finrank_iff.mp (by omega))
    (fun _ hx => hnz _ (M_sub a η J hx))
  -- Move the factor across the pairing, then count dimensions in the dual space.
  have hc := Submodule.finrank_mono ((le_coordinateOrthogonal_mul_iff _ _ _).mpr horth)
  rw [finrank_coordinateOrthogonal] at hc
  have hambient := (M3 a η J * B0 a η).finrank_le
  rw [Module.finrank_pi] at hambient
  have hs := Submodule.finrank_sup_add_finrank_inf_eq (radical a η J) a.toCoefficients.gamma.range
  rw [a.finrank_range_gamma,Fintype.card_fin] at hs
  omega

theorem full_core (hs : strong a J) (h1 : (1 : I → K) ∈ M3 a η J)
    (d : D3 a η J) (hd : d ≠ 0) (hz : ∀ u, J * first a η J d u = 0) :
    Submodule.span K (a.U '' {i | d.val i ≠ 0}) = ⊤ := by
  classical
  let G := {i | d.val i ≠ 0}
  have top : groupCore a G = ⊤ := by
    by_contra h
    obtain ⟨u,hu⟩ := h1
    have hc : first a η J d u = 0 := by
      ext i j
      let x : V K := Pi.single j (1 : K)
      let v : groupCore a G := ⟨_,columns a η J d u x⟩
      have he : J.mulVecLin.domRestrict (groupCore a G) v =
          J.mulVecLin.domRestrict (groupCore a G) 0 := by
        rw [map_zero]
        change J *ᵥ (first a η J d u *ᵥ x) = 0
        rw [mulVec_mulVec,hz,zero_mulVec]
      have hv : first a η J d u *ᵥ x = 0 := congrArg Subtype.val (hs G h he)
      simpa [x] using congrFun hv i
    have he := gamma_first a η J d u
    rw [hc,map_zero,hu,one_mul] at he
    exact hd (Subtype.ext he.symm)
  apply top_unique
  intro T ht
  clear ht
  induction T using Matrix.induction_on with
  | h_add X Y hX hY => exact Submodule.add_mem _ hX hY
  | h_std_basis i j c =>
    have hm : Pi.single i (1 : K) ∈ groupCore a G := by rw [top]; trivial
    have he : Matrix.single i j c = c • Matrix.single i j (1 : K) := by simp
    rw [he,Matrix.single_eq_single_vecMulVec_single]
    exact Submodule.smul_mem _ c (hm _)

theorem pencil_injective (hη : η ≠ 0) (R : Test K) (hR : J*R=1)
    (hs : strong a J) (h1 : (1 : I → K) ∈ M3 a η J)
    (hnz : ∀ m ∈ Rank344.M a η, ∀ y ∈ B0 a η, m*y = 0 → m = 0 ∨ y = 0)
    (hr : Fintype.card I ≤ 37) : Function.Injective (pencil a η J) := by
  have zero (d : D3 a η J) (hd : pencil a η J d = 0) : d = 0 := by
    by_contra hne
    have hz (u : P3 K) : J * first a η J d u = 0 := by
      apply rowLinearEquiv.injective
      rw [map_zero]
      exact DFunLike.congr_fun hd u
    have top := full_core a η J hs h1 d hne hz
    let T := (LinearMap.mulLeft K d.val).comp
      (a.toCoefficients.alpha.comp (mulRightLinearMap (Fin 4) K J))
    have inj : Function.Injective T := by
      apply LinearMap.ker_eq_bot.mp
      apply LinearMap.ker_eq_bot'.mpr
      intro X hX
      have eq : X*J = 0 := eq_zero_of_weighted_trace_products a.U d.val top (X*J)
        (fun i => congrFun hX i)
      rw [← Matrix.mul_one X,← hR,← Matrix.mul_assoc,eq,Matrix.zero_mul]
    have sub : T.range ≤ radical a η J := by
      rintro _ ⟨X,rfl⟩
      apply mem_conductor.mpr
      rintro _ ⟨u,rfl⟩
      change readV a (word a η J u * (d.val * a.toCoefficients.alpha (X*J))) = 0
      rw [← mul_assoc,← gamma_first,read_prod,Matrix.mul_assoc,hz,Matrix.mul_zero]
    have dim := Submodule.finrank_mono sub
    rw [LinearMap.finrank_range_of_inj inj,Module.finrank_matrix,Fintype.card_fin,
      Fintype.card_fin,finrank_self] at dim
    have cap := small_radical a η J hη R hR hnz hr
    omega
  intro d e h
  exact sub_eq_zero.mp (zero (d-e) (by rw [map_sub,h,sub_self]))

end
end Projection44
