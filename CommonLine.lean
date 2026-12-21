module

public import Kernel

@[expose] public section

/-! If a common line is killed by every second-conductor value, the
projected reciprocal families take values on that line. The fourth
row can cost at most one dimension of the first conductor. -/
namespace Projection44
open MMRank Matrix Module Rank344
noncomputable section

section Abstract
variable {K U S F Z : Type*} [Field K] [IsAlgClosed K]
  [AddCommGroup U] [Module K U] [FiniteDimensional K U]
  [AddCommGroup S] [Module K S] [FiniteDimensional K S]
  [AddCommGroup F] [Module K F]
  [AddCommGroup Z] [Module K Z]

def moduloLine (U : Type*) [AddCommGroup U] [Module K U] (L : Submodule K S) :
    (U →ₗ[K] S) →ₗ[K] (U →ₗ[K] (S ⧸ L)) := LinearMap.llcomp K U S _ L.mkQ

theorem common_quotient (hu : finrank K U = 3) (hs : finrank K S = 4)
    (B : Z →ₗ[K] U →ₗ[K] S →ₗ[K] F) (L : Submodule K S) (hL : finrank K L = 1)
    (hb : ∀ u, u ≠ 0 → L = blocked B u) :
    finrank K ((jointSymmetrizer B).map (moduloLine U L)) ≤ 1 ∧
    ∀ T ∈ (jointSymmetrizer B).map (moduloLine U L), ∀ u, u ≠ 0 → T u = 0 → T = 0 := by
  have hz : ∀ T ∈ (jointSymmetrizer B).map (moduloLine U L),
      ∀ u, u ≠ 0 → T u = 0 → T = 0 := by
    rintro _ ⟨C,hc,rfl⟩ u hu0 he
    have hm : C u ∈ L := (Submodule.Quotient.mk_eq_zero L).mp he
    apply LinearMap.ext
    intro v
    apply (Submodule.Quotient.mk_eq_zero L).mpr
    rw [hb u hu0]
    apply mem_blocked.mpr
    intro z
    rw [hc z u v]
    by_cases h : v = 0
    · simp [h]
    rw [hb v h] at hm
    exact mem_blocked.mp hm z
  have dim : finrank K (⊤ : Submodule K (S ⧸ L)) ≤ 3 := by
    rw [finrank_top,Submodule.finrank_quotient,hs,hL]
  exact ⟨small_injective hu _ dim _ (by intros; trivial) hz,hz⟩

theorem common_sym_zero (hu : finrank K U = 3) (hs : finrank K S = 4)
    (B : Z →ₗ[K] U →ₗ[K] S →ₗ[K] F) (L : Submodule K S) (hL : finrank K L = 1)
    (hb : ∀ u, u ≠ 0 → L = blocked B u)
    (Y : U →ₗ[K] U →ₗ[K] S) (hy : ∀ u, Y u ∈ jointSymmetrizer B)
    (sym : ∀ u v, Y u v = Y v u) : ∀ u v, Y u v ∈ L := by
  obtain ⟨dim,hnz⟩ := common_quotient hu hs B L hL hb
  let T := (moduloLine U L).comp Y
  have sub : T.range ≤ (jointSymmetrizer B).map (moduloLine U L) := by
    rintro _ ⟨u,rfl⟩
    exact ⟨_,hy u,rfl⟩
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
    change L.mkQ (Y u w) = 0
    rw [sym]
    exact DFunLike.congr_fun (LinearMap.mem_ker.mp hw) u
  exact (Submodule.Quotient.mk_eq_zero L).mp (DFunLike.congr_fun hzero v)
end Abstract

variable {K I : Type*} [Field K] [Fintype I]
variable (a : Square K I) (η : V K) (J : Chart K)

def rowLift (x : V K) : D3 a η J →ₗ[K] P3 K →ₗ[K] V K where
  toFun d := (vecMulBilin K K x).comp (first a η J d)
  map_add' d e := by
    apply LinearMap.ext
    intro u
    have add : first a η J (d+e) u = first a η J d u + first a η J e u := by
      apply a.gamma_injective
      rw [map_add,gamma_first,gamma_first,gamma_first]
      exact mul_add _ _ _
    simp only [LinearMap.comp_apply,LinearMap.add_apply,add,map_add]
  map_smul' c d := by
    apply LinearMap.ext
    intro u
    have scale : first a η J (c • d) u = c • first a η J d u := by
      apply a.gamma_injective
      rw [map_smul,gamma_first,gamma_first]
      exact mul_smul_comm _ _ _
    simp only [LinearMap.comp_apply,LinearMap.smul_apply,scale,map_smul,RingHom.id_apply]

theorem rowLift_mem (x : V K) (d : D3 a η J) :
    rowLift a η J x d ∈ jointSymmetrizer (family a η J) := by
  intro z u v
  apply Subtype.ext
  change (x ᵥ* first a η J d v) ᵥ* second a η J z u =
    (x ᵥ* first a η J d u) ᵥ* second a η J z v
  rw [vecMul_vecMul,vecMul_vecMul,compatibility]

omit [Fintype I] in
theorem extra_row (hJ : Function.Injective J.vecMulLinear) :
    ∃ x : V K, J.vecMulLinear.range ⊔ Submodule.span K {x} = ⊤ := by
  have dim : finrank K J.vecMulLinear.range = 3 := by
    rw [LinearMap.finrank_range_of_inj hJ]
    simp
  have hn : J.vecMulLinear.range ≠ ⊤ := by
    intro he
    rw [he,finrank_top,Module.finrank_fintype_fun_eq_card,Fintype.card_fin] at dim
    contradiction
  obtain ⟨x,hx⟩ := IsConcreteLE.exists_of_lt (lt_top_iff_ne_top.mpr hn)
  refine ⟨x,Submodule.eq_top_of_finrank_eq ?_⟩
  rw [Submodule.finrank_sup_span_singleton hx.2,dim,Module.finrank_fintype_fun_eq_card,
    Fintype.card_fin]

theorem no_common [IsAlgClosed K] (R : Test K) (fr : Frame a η J R)
    (hlen : Fintype.card I ≤ 36) (hz : 7 ≤ finrank K (Z3 a η J))
    (hd : 4 ≤ finrank K (D3 a η J)) (L : Submodule K (V K)) (hL : finrank K L = 1) :
    ¬∀ u, L ≤ blocked (family a η J) u := by
  intro common
  have hu : finrank K (P3 K) = 3 := by simp [P3]
  have hs : finrank K (V K) = 4 := by simp [V]
  have hf : finrank K (coordinateHyperplane η) = 3 := by
    have h := hyper_dim η fr.hη
    omega
  have hi := rows_inj J R fr.hR
  have cap := capacity _ (family_nz a η J fr.hη hi fr.h1 fr.hnz) hs hf hz
  have line : ∀ u, u ≠ 0 → L = blocked (family a η J) u :=
    fun u h => Submodule.eq_of_le_of_finrank_le (common u) ((cap u h).trans_eq hL.symm)
  have proj (d : D3 a η J) (u v : P3 K) : (v ᵥ* J) ᵥ* first a η J d u ∈ L := by
    have h := common_sym_zero hu hs (family a η J) L hL line (pencil a η J d)
      (fun w => joint a η J fr.hη (pencil_into a η J _ ⟨d,rfl⟩ w))
      (pencil_sym a η J fr.hη _ ⟨d,rfl⟩) u v
    change rowLinearEquiv (J * first a η J d u) v ∈ L at h
    rwa [rowLinearEquiv_apply,Matrix.vecMulLinear_apply,← vecMul_vecMul] at h
  obtain ⟨x,hx⟩ := extra_row J hi
  let f := (moduloLine (P3 K) L).comp (rowLift a η J x)
  have sub : f.range ≤ (jointSymmetrizer (family a η J)).map (moduloLine (P3 K) L) := by
    rintro _ ⟨d,rfl⟩
    exact ⟨_,rowLift_mem a η J x d,rfl⟩
  have dim := (Submodule.finrank_mono sub).trans (common_quotient hu hs _ L hL line).1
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
    (fun m hm d hd => nozero a η J fr.hη fr.hgen hi fr.hg fr.h1 hlen m hm d (hle hd))
  omega

end
end Projection44
