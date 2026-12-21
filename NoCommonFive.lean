module

public import LinePencil
public import ProjectionLine
public import ExtraOne

@[expose] public section

/-! A blocked line is impossible when the projected first and
second conductors have dimensions at least three and four. -/
namespace Five39
open Matrix Module MMRank Projection44 Rank38 Square39 Moving39
noncomputable section
variable {K I : Type*} [Field K] [Fintype I]
variable (a : Square K I)

open Rank344
variable (η : V K) (J : Chart K) (R : Test K) (f₀ : V K)

theorem no_common [IsAlgClosed K] (rd : Ready a η J R f₀) (hr : Fintype.card I = 38)
    (mx : Maximal a η) (safe : safeAmple (pts a η) J) (hz : 4 ≤ finrank K (Z3 a η J))
    (hd : 3 ≤ finrank K (D3 a η J)) (L : Submodule K (V K)) (hL : finrank K L = 1) :
    ¬∀ u, L ≤ blocked (family a η J) u := by
  have fr := rd.core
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
  have small : finrank K (reducedG a η J L) ≤ 1 :=
    quotient_small hu hs' _ cap free _ (reduced_joint _ L common)
  have proj (d : D3 a η J) (u v : P3 K) : (v ᵥ* J) ᵥ* first a η J d u ∈ L := by
    rcases quotient_alternative hu hs' _ cap free _ (reduced_joint _ L common) with good|bad
    · have h := projected_line a η J L fr.hη good.1 good.2 d u v
      change rowLinearEquiv (J * first a η J d u) v ∈ L at h
      rwa [rowLinearEquiv_apply,Matrix.vecMulLinear_apply,← vecMul_vecMul] at h
    obtain ⟨P,dp,kill⟩ := bad
    by_cases dim : 4 ≤ finrank K (projected a η J)
    · obtain ⟨w,_,onto⟩ := expensive_plane a η J R P dp f₀ rd hr hd dim
        (plane_small a η J L fr.hη hL P kill)
      exact (full_missing _ _ _ L fr.hη hL small w onto).elim
    have le := plane_fills a η J L hL R fr rd.nonzero hr hd P dp kill
    have eq := Submodule.eq_of_le_of_finrank_le le
      (by rw [finrank_matricesInto,hL,Fintype.card_fin];omega)
    have mem : J * first a η J d u ∈ projected a η J := (Rank38.Y a η J d u).property
    have h := (mem_matricesInto L _).mp (eq.ge mem) ⟨v,rfl⟩
    rwa [Matrix.vecMulLinear_apply,← vecMul_vecMul] at h
  obtain ⟨x,hx⟩ := extra_row J hi
  let f := (moduloLine (P3 K) L).comp (rowLift a η J x)
  have sub : f.range ≤ (jointSymmetrizer (family a η J)).map (moduloLine (P3 K) L) := by
    rintro _ ⟨d,rfl⟩
    exact ⟨_,rowLift_mem a η J x d,rfl⟩
  have dim := (Submodule.finrank_mono sub).trans small
  let N := f.ker.map (D3 a η J).subtype
  have nd : 2 ≤ finrank K N := by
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
  have hle : N ≤ D3 a η J := by rintro _ ⟨d,_,rfl⟩;exact d.property
  exact no_line_pencil a η J R f₀ rd hr mx safe L hL N hle nd prod

end
end Five39

#print axioms Five39.no_common
