module

public import AmpleGrowth

@[expose] public section

/-! A common blocked line is impossible when both projected
conductors have dimension at least four. -/
namespace Square39
open Matrix Module MMRank Projection44
noncomputable section
variable {K I : Type*} [Field K] [Fintype I]
variable (a : Square K I)

open Rank38 Rank344

section
variable {U S F Z : Type*}
  [AddCommGroup U] [Module K U] [AddCommGroup S] [Module K S]
  [AddCommGroup F] [Module K F] [AddCommGroup Z] [Module K Z]
variable (B : Z →ₗ[K] U →ₗ[K] S →ₗ[K] F) (L : Submodule K S)
variable (h : ∀ u, L ≤ blocked B u)
variable [FiniteDimensional K S] [FiniteDimensional K F]

theorem reduced_cap4 (hnz : ∀ z u, B z u = 0 → z = 0 ∨ u = 0)
    (hs : finrank K S = 4) (hf : finrank K F = 3)
    (hz : 4 ≤ finrank K Z) (hl : finrank K L = 1)
    (u : U) (hu : u ≠ 0) : finrank K (blocked (reduced B L h) u) ≤ 1 := by
  let T := reduced B L h
  have hi : Function.Injective (T.flip u) := by
    apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    intro z he
    exact (hnz z u (LinearMap.ext (fun s => DFunLike.congr_fun he (L.mkQ s)))).resolve_right hu
  have he := finrank_le_annihilator_capacity (blocked T u) ⊤ (T.flip u) hi
    (fun _ => le_top) (fun z _ hy => mem_blocked.mp hy z)
  rw [finrank_top,hf,Submodule.finrank_quotient,hs,hl] at he
  change finrank K (blocked T u) ≤ 1
  omega

end

variable (η : V K) (J : Chart K)

theorem no_common38 [IsAlgClosed K] (hn : a.toCoefficients.NonzeroTerms) (R : Test K)
    (fr : Frame a η J R) (hlen : Fintype.card I ≤ 38) (safe : safeAmple (pts a η) J) (hz : 4 ≤ finrank K (Z3 a η J))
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
  have cap := reduced_cap4 _ L common bnz hs hf hz hL
  have free := reduced_free _ L common hL (common_small a η J R fr safe hz)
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
      (fun m hm d hd => projected_nozero38 a η J hn fr.hη fr.hgen hi fr.hg fr.h1 hlen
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
    (fun m hm d hd => projected_nozero38 a η J hn fr.hη fr.hgen hi fr.hg fr.h1 hlen m hm d (hle hd))
  omega


end
end Square39
