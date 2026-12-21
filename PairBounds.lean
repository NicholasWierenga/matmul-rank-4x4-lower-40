module

public import SliceData

@[expose] public section

/-! Puncturing the second conductor can be avoided by working with
its two products in the original twelve-dimensional code. -/
namespace Rank38
open Matrix Module MMRank Projection44
noncomputable section

variable {K I : Type*} [Field K] [Fintype I]

def pairDiff (B : Submodule K (I → K)) (x y : I → K) : (B × B) →ₗ[K] (I → K) :=
  ((LinearMap.mulLeft K y).comp (B.subtype.comp (LinearMap.fst K B B))) -
    ((LinearMap.mulLeft K x).comp (B.subtype.comp (LinearMap.snd K B B)))

omit [Fintype I] in
theorem pair_left (B : Submodule K (I → K)) (x y : I → K)
    (z : (pairDiff B x y).ker) : y * z.val.1.val = x * z.val.2.val :=
  sub_eq_zero.mp z.property

theorem pair_size (B : Submodule K (I → K)) (x y : I → K) :
    2 * finrank K B ≤ finrank K (plane x y * B) + finrank K (pairDiff B x y).ker := by
  have sub : (pairDiff B x y).range ≤ plane x y * B := by
    rintro _ ⟨⟨p,q⟩,rfl⟩
    have hx : x ∈ plane x y := Submodule.subset_span (by simp)
    have hy : y ∈ plane x y := Submodule.subset_span (by simp)
    exact Submodule.sub_mem _ (Submodule.mul_mem_mul hy p.property)
      (Submodule.mul_mem_mul hx q.property)
  have ht := (pairDiff B x y).finrank_range_add_finrank_ker
  rw [Module.finrank_prod] at ht
  have cap := Submodule.finrank_mono sub
  omega

variable (a : Square K I) (η : V K) (J : Chart K) (u v : P3 K)

abbrev Pairs := (pairDiff (B0 a η) (word a η J u) (word a η J v)).ker

def betaRead : B0 a η →ₗ[K] M4 K :=
  (LinearEquiv.ofInjective a.toCoefficients.beta a.beta_injective).symm.toLinearMap.comp
    (Submodule.inclusion (beta_sub a η))

theorem beta_read (p : B0 a η) : a.toCoefficients.beta (betaRead a η p) = p.val := by
  let e := LinearEquiv.ofInjective a.toCoefficients.beta a.beta_injective
  exact congrArg Subtype.val (e.apply_symm_apply (Submodule.inclusion (beta_sub a η) p))

theorem read_into (p : B0 a η) :
    betaRead a η p ∈ matricesInto (S := Fin 4) (coordinateHyperplane η) := by
  obtain ⟨C,hC,he⟩ := p.property
  rwa [a.beta_injective ((beta_read a η p).trans he.symm)]

def firstPair : Pairs a η J u v →ₗ[K] M4 K :=
  (betaRead a η).comp ((LinearMap.fst K (B0 a η) (B0 a η)).comp (Pairs a η J u v).subtype)

def secondPair : Pairs a η J u v →ₗ[K] M4 K :=
  (betaRead a η).comp ((LinearMap.snd K (B0 a η) (B0 a η)).comp (Pairs a η J u v).subtype)

theorem pair_relation (z : Pairs a η J u v) :
    word a η J v * a.toCoefficients.beta (firstPair a η J u v z) =
    word a η J u * a.toCoefficients.beta (secondPair a η J u v z) := by
  change word a η J v * a.toCoefficients.beta (betaRead a η z.val.1) =
    word a η J u * a.toCoefficients.beta (betaRead a η z.val.2)
  rw [beta_read,beta_read]
  exact pair_left _ _ _ z

theorem pair_inj (R : Test K) (fr : Frame a η J R) (h : Independent u v)
    (c d : K) (hn : c ≠ 0 ∨ d ≠ 0) :
    Function.Injective (c • firstPair a η J u v + d • secondPair a η J u v) := by
  intro z z' he
  let p := z.val.1.val - z'.val.1.val
  let q := z.val.2.val - z'.val.2.val
  have rel : word a η J v * p = word a η J u * q := by
    unfold p q
    rw [mul_sub,mul_sub,pair_left _ _ _ z,pair_left _ _ _ z']
  have e : c • p + d • q = 0 := by
    have hβ := congrArg a.toCoefficients.beta he
    change a.toCoefficients.beta (c • betaRead a η z.val.1 + d • betaRead a η z.val.2) =
      a.toCoefficients.beta (c • betaRead a η z'.val.1 + d • betaRead a η z'.val.2) at hβ
    simp only [map_add,map_smul,beta_read] at hβ
    unfold p q
    rw [smul_sub,smul_sub,sub_add_sub_comm,hβ,sub_self]
  let m := word a η J (c • u + d • v)
  have h0 : m ≠ 0 := fun eq => h.combo c d hn
    (word_injective a η J fr.hη (rows_inj J R fr.hR) (eq.trans (map_zero _).symm))
  have hz := fr.hnz m (M_sub a η J (show m ∈ M3 a η J from ⟨_,rfl⟩))
  have hp : p = 0 := by
    apply Or.resolve_left (hz p ((B0 a η).sub_mem z.val.1.property z'.val.1.property) _) h0
    unfold m
    rw [map_add,map_smul,map_smul,add_mul,smul_mul_assoc,smul_mul_assoc,rel,
      ← mul_smul_comm,← mul_smul_comm,← mul_add,e,mul_zero]
  have hq : q = 0 := by
    apply Or.resolve_left (hz q ((B0 a η).sub_mem z.val.2.property z'.val.2.property) _) h0
    unfold m
    rw [map_add,map_smul,map_smul,add_mul,smul_mul_assoc,smul_mul_assoc,← rel,
      ← mul_smul_comm,← mul_smul_comm,← mul_add,e,mul_zero]
  exact Subtype.ext (Prod.ext (Subtype.ext (sub_eq_zero.mp hp)) (Subtype.ext (sub_eq_zero.mp hq)))

omit [Fintype I] in
theorem block_cap {Z : Type*} [AddCommGroup Z] [Module K Z] (hη : η ≠ 0)
    (T : Z →ₗ[K] M4 K) (inj : Function.Injective T)
    (mem : ∀ z, T z ∈ matricesInto (S := Fin 4) (coordinateHyperplane η))
    (s : V K) (hs : s ≠ 0) (hz : ∀ z, s ᵥ* T z = 0) : finrank K Z ≤ 9 := by
  let F := coordinateHyperplane η
  let L := Submodule.span K {s}
  have into (z : Z) : (rowLinearEquiv (T z)).range ≤ F := by
    rw [rowLinearEquiv_apply]
    exact (mem_matricesInto F _).mp (mem z)
  have kill (z : Z) : L ≤ (rowLinearEquiv (T z)).ker := by
    rw [Submodule.span_singleton_le_iff_mem,rowLinearEquiv_apply]
    exact hz z
  let f := rowLinearEquiv.toLinearMap.comp T
  have hi : Function.Injective f := fun _ _ e =>
    inj (rowLinearEquiv.injective e)
  have cap := finrank_le_annihilator_capacity L F f hi into kill
  have hf : finrank K F = 3 := by
    have ht : finrank K F + 1 = 4 := hyper_dim η hη
    omega
  rw [show finrank K L = 1 from finrank_span_singleton hs,
    show finrank K (V K) = 4 by simp [V],hf] at cap
  exact cap

theorem pair_no_block (R : Test K) (fr : Frame a η J R) (h : Independent u v)
    (ha : finrank K (A2 a η J u v) ≤ 14)
    (c d : K) (hn : c ≠ 0 ∨ d ≠ 0) (s : V K)
    (hz : ∀ z, s ᵥ* (c • firstPair a η J u v z + d • secondPair a η J u v z) = 0) :
    s = 0 := by
  by_contra hs
  let T := c • firstPair a η J u v + d • secondPair a η J u v
  have mem (z : Pairs a η J u v) :
      T z ∈ matricesInto (S := Fin 4) (coordinateHyperplane η) := by
    change c • betaRead a η z.val.1 + d • betaRead a η z.val.2 ∈ _
    exact Submodule.add_mem _ (Submodule.smul_mem _ _ (read_into a η z.val.1))
      (Submodule.smul_mem _ _ (read_into a η z.val.2))
  let _ : AddCommGroup (Pairs a η J u v) := Submodule.addCommGroup
    (R := K) (M := ↥(B0 a η) × ↥(B0 a η)) _
  have cap := block_cap (Z := ↥(Pairs a η J u v)) η fr.hη T
    (pair_inj a η J u v R fr h c d hn) mem s hs hz
  have hf : finrank K (coordinateHyperplane η) = 3 := by
    have ht := hyper_dim η fr.hη
    omega
  have hb : finrank K (B0 a η) = 12 := by
    rw [B0,a.finrank_betaInto,Fintype.card_fin,show finrank K (coordinateHyperplane η) = 3 from hf]
  have lo := pair_size (B0 a η) (word a η J u) (word a η J v)
  change 2 * finrank K (B0 a η) ≤
    finrank K (A2 a η J u v) + finrank K (Pairs a η J u v) at lo
  omega

def rowPairs : Submodule K (V K × V K) where
  carrier := {p | ∀ z, p.1 ᵥ* secondPair a η J u v z = p.2 ᵥ* firstPair a η J u v z}
  zero_mem' := by simp
  add_mem' := by
    intro p q hp hq z
    simp only [Prod.fst_add,Prod.snd_add,add_vecMul,hp z,hq z]
  smul_mem' := by
    intro c p hp z
    simp only [Prod.smul_fst,Prod.smul_snd,smul_vecMul,hp z]

theorem pair_regular (R : Test K) (fr : Frame a η J R) (h : Independent u v)
    (ha : finrank K (A2 a η J u v) ≤ 14) (p : rowPairs a η J u v)
    (c d : K) (hn : c ≠ 0 ∨ d ≠ 0) (he : c • p.val.1 + d • p.val.2 = 0) : p = 0 := by
  have kill := pair_no_block a η J u v R fr h ha c d hn
  apply Subtype.ext
  apply Prod.ext
  · apply kill
    intro z
    rw [vecMul_add,vecMul_smul,vecMul_smul,p.property,
      ← smul_vecMul,← smul_vecMul,← add_vecMul,he,zero_vecMul]
  · apply kill
    intro z
    rw [vecMul_add,vecMul_smul,vecMul_smul,← p.property,
      ← smul_vecMul,← smul_vecMul,← add_vecMul,he,zero_vecMul]

end
end Rank38
