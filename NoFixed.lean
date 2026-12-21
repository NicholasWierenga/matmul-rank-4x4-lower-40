module

public import ThreeQuotient

@[expose] public section

/-! No nonzero vector is blocked at every row. -/
namespace Rank38
open MMRank Matrix Module Projection44 Rank344
noncomputable section

variable {K I : Type*} [Field K] [Fintype I]
variable (a : Square K I) (η : V K) (J : Chart K)

theorem fixed_small [IsAlgClosed K] (R : Test K) (fr : Frame a η J R)
    (hz : 6 ≤ finrank K (Z3 a η J)) (L : Submodule K (V K))
    (fixed : ∀ u, L ≤ blocked (family a η J) u) : finrank K L ≤ 1 := by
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
  have he := (Submodule.finrank_mono cov).trans cap
  omega

theorem projected_line (L : Submodule K (V K)) (frη : η ≠ 0)
    (dim : finrank K ((jointSymmetrizer (family a η J)).map (moduloLine (P3 K) L)) ≤ 1)
    (hnz : ∀ T ∈ (jointSymmetrizer (family a η J)).map (moduloLine (P3 K) L),
      ∀ u, u ≠ 0 → T u = 0 → T = 0) (d : D3 a η J) :
    ∀ u v, pencil a η J d u v ∈ L := by
  have hu : finrank K (P3 K) = 3 := by simp [P3]
  let T := (moduloLine (P3 K) L).comp (pencil a η J d)
  have sub : T.range ≤ (jointSymmetrizer (family a η J)).map (moduloLine (P3 K) L) := by
    rintro _ ⟨u,rfl⟩
    exact ⟨_,joint a η J frη (pencil_into a η J _ ⟨d,rfl⟩ u),rfl⟩
  have he := (Submodule.finrank_mono sub).trans dim
  have hk : T.ker ≠ ⊥ := by
    intro h
    have hd := T.finrank_range_add_finrank_ker
    rw [h,finrank_bot] at hd
    omega
  obtain ⟨w,hw,hw0⟩ := Submodule.ne_bot_iff _ |>.mp hk
  intro u v
  have hzero : T u = 0 := by
    apply hnz _ (sub ⟨u,rfl⟩) w hw0
    change L.mkQ (pencil a η J d u w) = 0
    rw [pencil_sym a η J frη _ ⟨d,rfl⟩]
    exact DFunLike.congr_fun (LinearMap.mem_ker.mp hw) u
  exact (Submodule.Quotient.mk_eq_zero L).mp (DFunLike.congr_fun hzero v)

theorem fixed_impossible [IsAlgClosed K] (hn : a.toCoefficients.NonzeroTerms) (R : Test K)
    (fr : Frame a η J R) (hlen : Fintype.card I ≤ 37) (hz : 6 ≤ finrank K (Z3 a η J))
    (hd : 4 ≤ finrank K (D3 a η J)) (L : Submodule K (V K)) (hL : finrank K L = 1) :
    ¬∀ u, L ≤ blocked (family a η J) u := by
  intro common
  have hu : finrank K (P3 K) = 3 := by simp [P3]
  have hs : finrank K (V K) = 4 := by simp [V]
  have hf : finrank K (coordinateHyperplane η) = 3 := by
    have h := hyper_dim η fr.hη
    omega
  have hi := rows_inj J R fr.hR
  have bnz := family_nz a η J fr.hη hi fr.h1 fr.hnz
  have cap := reduced_cap _ L common bnz hs hf hz hL
  have free := reduced_free _ L common hL (fixed_small a η J R fr hz)
  have hs' : finrank K (V K ⧸ L) = 3 := by rw [Submodule.finrank_quotient,hs,hL]
  obtain good|bad := quotient_alternative hu hs' _ cap free _ (reduced_joint _ L common)
  case inr =>
    obtain ⟨P,hP,kill⟩ := bad
    let M := P.map (word a η J)
    have hm : finrank K M = 2 := by
      rw [show M = P.map (word a η J) from rfl,
        ← LinearMap.range_domRestrict,LinearMap.finrank_range_of_inj (show Function.Injective ((word a η J).domRestrict P) from fun _ _ he => Subtype.ext (word_injective a η J fr.hη hi he)),hP]
    have prod : M * D3 a η J ≤ (matricesInto (S := Fin 4) L).map a.toCoefficients.gamma := by
      apply Submodule.mul_le.mpr
      rintro _ ⟨u,hp,rfl⟩ y hy
      let d : D3 a η J := ⟨y,hy⟩
      refine ⟨_,(mem_matricesInto L _).mpr ?_,gamma_first a η J d u⟩
      rintro _ ⟨x,rfl⟩
      exact (Submodule.Quotient.mk_eq_zero L).mp
        (kill _ ⟨_,rowLift_mem a η J x d,rfl⟩ hp)
    have upper := (Submodule.finrank_mono prod).trans (Submodule.finrank_map_le _ _)
    rw [finrank_matricesInto,hL,Fintype.card_fin] at upper
    have lower := coordinate_product_growth_of_noZeroDivisors M (D3 a η J)
      (Submodule.one_le_finrank_iff.mp (by omega)) (Submodule.one_le_finrank_iff.mp (by omega))
      (fun m hm d hd => projected_nozero37 a η J hn fr.hη fr.hgen hi fr.hg fr.h1 hlen
        m (by obtain ⟨u,_,rfl⟩ := hm; exact ⟨u,rfl⟩) d hd)
    omega
  have proj (d : D3 a η J) (u v : P3 K) : (v ᵥ* J) ᵥ* first a η J d u ∈ L := by
    have h := projected_line a η J L fr.hη good.1 good.2 d u v
    change rowLinearEquiv (J * first a η J d u) v ∈ L at h
    rwa [rowLinearEquiv_apply,Matrix.vecMulLinear_apply,← vecMul_vecMul] at h
  obtain ⟨x,hx⟩ := extra_row J hi
  let f := (moduloLine (P3 K) L).comp (rowLift a η J x)
  have sub : f.range ≤ (jointSymmetrizer (family a η J)).map (moduloLine (P3 K) L) := by
    rintro _ ⟨d,rfl⟩
    exact ⟨_,rowLift_mem a η J x d,rfl⟩
  have dim := (Submodule.finrank_mono sub).trans good.1
  let N := f.ker.map (D3 a η J).subtype
  have nd : 3 ≤ finrank K N := by
    unfold N
    rw [Submodule.finrank_map_subtype_eq]
    have h := LinearMap.finrank_range_add_finrank_ker (K := K) (V := ↥(D3 a η J))
      (V₂ := P3 K →ₗ[K] ((V K) ⧸ L)) f
    omega
  have prod : M3 a η J * N ≤ (matricesInto (S := Fin 4) L).map a.toCoefficients.gamma := by
    apply Submodule.mul_le.mpr
    rintro _ ⟨u,rfl⟩ _ ⟨d,hker,rfl⟩
    refine ⟨_,(mem_matricesInto L _).mpr ?_,gamma_first a η J d u⟩
    rintro _ ⟨v,rfl⟩
    have hm : v ∈ J.vecMulLinear.range ⊔ Submodule.span K {x} := by rw [hx]; trivial
    obtain ⟨_,⟨w,rfl⟩,_,hg,rfl⟩ := Submodule.mem_sup.mp hm
    obtain ⟨c,rfl⟩ := Submodule.mem_span_singleton.mp hg
    have hv : x ᵥ* first a η J d u ∈ L :=
      (Submodule.Quotient.mk_eq_zero L).mp (DFunLike.congr_fun (LinearMap.mem_ker.mp hker) u)
    rw [map_add,map_smul]
    exact L.add_mem (proj d u w) (L.smul_mem c hv)
  have upper := (Submodule.finrank_mono prod).trans (Submodule.finrank_map_le _ _)
  rw [finrank_matricesInto,hL,Fintype.card_fin] at upper
  have hm : finrank K (M3 a η J) = 3 := by
    rw [M3,LinearMap.finrank_range_of_inj (word_injective a η J fr.hη hi)]
    exact hu
  have hle : N ≤ D3 a η J := by rintro _ ⟨d,_,rfl⟩; exact d.property
  have lower := coordinate_product_growth_of_noZeroDivisors (M3 a η J) N
    (Submodule.one_le_finrank_iff.mp (by omega)) (Submodule.one_le_finrank_iff.mp (by omega))
    (fun m hm d hd => projected_nozero37 a η J hn fr.hη fr.hgen hi fr.hg fr.h1 hlen m hm d (hle hd))
  omega


end
end Rank38
