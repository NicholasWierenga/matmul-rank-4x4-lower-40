module

public import ActiveAll40
public import EqualityRead39

@[expose] public section

/-!
# Plane estimates for a three-dimensional second conductor

This specializes the two-direction and skew estimates from Square39 to
length 39. The sharper rectangular bound still gives at most three equal
projected labels, which is needed at product dimension fourteen.
-/
namespace Length39.Three
open Matrix Module MMRank Projection44 Rank38 Square39 Moving39 Rank344 Five39 High39
noncomputable section
variable {K I : Type*} [Field K] [Fintype I]
variable (a : Square K I) (η : V K) (J : Chart K)

theorem broad_label (hr : Fintype.card I = 39) : ∃ i, Square39.broad (a.V i) := by
  by_contra! bad
  have le : ∑ i, finrank K (rowImage a i ⊤) ≤ ∑ _i : I, 1 := by
    apply Finset.sum_le_sum
    intro i _
    apply (image_le a i ⊤).trans
    have tiny : ∃ s : V K, s ≠ 0 ∧ ∀ y : V K, s ⬝ᵥ y = 0 → a.V i *ᵥ y = 0 := by
      by_contra! h
      apply bad i
      intro s sn hs
      obtain ⟨y,hy,hn⟩ := h s sn
      exact hn (hs y hy)
    obtain ⟨s,sn,hs⟩ := tiny
    have sub : coordinateHyperplane s ≤ (a.V i).mulVecLin.ker := fun y hy => hs y hy
    have n := Submodule.finrank_mono sub
    have d := hyper_dim s sn
    have r := (a.V i).mulVecLin.finrank_range_add_finrank_ker
    change finrank K (a.V i).vecMulLinear.range ≤ 1
    rw [← matrix_rank_eq_finrank_rowRange]
    change finrank K (a.V i).mulVecLin.range ≤ 1
    rw [show finrank K (V K) = 4 by simp [V]] at r
    omega
  have d := (crossed a ⊤).trans le
  simp [V,hr] at d

variable (u v : P3 K)

theorem wide_choice39 (R : Test K) (fr : Frame a η J R)
    (hr : Fintype.card I = 39) (ind : Independent u v)
    (ha : finrank K (A2 a η J u v) ≤ 15) (om : omitted a η J u v = ∅) :
    ∃ c d : K, ∀ p : rowPairs a η J u v, c • p.val.1 + d • p.val.2 = 0 → p = 0 := by
  obtain ⟨i,big⟩ := broad_label a hr
  let c := word a η J v i
  let d := -word a η J u i
  have nz : c ≠ 0 ∨ d ≠ 0 := by
    by_contra! h
    have hi : i ∈ omitted a η J u v := ⟨neg_eq_zero.mp h.2,h.1⟩
    rw [om] at hi
    exact hi
  let T := c • firstPair a η J u v + d • secondPair a η J u v
  have beta (z : Pairs a η J u v) : a.toCoefficients.beta (T z) i = 0 := by
    have e := congrFun (pair_relation a η J u v z) i
    simp only [T,LinearMap.add_apply,LinearMap.smul_apply,map_add,map_smul,Pi.smul_apply,
      Pi.add_apply,c,d,smul_eq_mul,neg_mul,← sub_eq_add_neg,sub_eq_zero]
    exact e
  have mem (z : Pairs a η J u v) :
      T z ∈ matricesInto (S := Fin 4) (coordinateHyperplane η) := by
    change c • betaRead a η z.val.1 + d • betaRead a η z.val.2 ∈ _
    exact Submodule.add_mem _ (Submodule.smul_mem _ _ (read_into a η z.val.1))
      (Submodule.smul_mem _ _ (read_into a η z.val.2))
  have lower : 9 ≤ finrank K (Pairs a η J u v) := by
    have hf : finrank K (coordinateHyperplane η) = 3 := by
      have ht := hyper_dim η fr.hη
      omega
    have hb : finrank K (B0 a η) = 12 := by rw [B0,a.finrank_betaInto,Fintype.card_fin,hf]
    have lo := pair_size (B0 a η) (word a η J u) (word a η J v)
    change 2 * finrank K (B0 a η) ≤
      finrank K (A2 a η J u v) + finrank K (Pairs a η J u v) at lo
    omega
  have kill (s : V K) (hs : ∀ z, s ᵥ* (c • firstPair a η J u v z + d • secondPair a η J u v z) = 0) :
      s = 0 := by
    by_contra hn
    apply no_broad_block _ _ _ R fr i big s hn
    intro x y hx hy
    let _ : AddCommGroup (Pairs a η J u v) := Submodule.addCommGroup
      (R := K) (M := ↥(B0 a η) × ↥(B0 a η)) _
    obtain ⟨z,hz⟩ := block_fill (Z:=↥(Pairs a η J u v)) η fr.hη T
      (pair_inj _ _ _ _ _ R fr ind c d nz) mem s hn hs lower x y hx hy
    rw [← hz,beta]
  refine ⟨c,d,?_⟩
  intro p he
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

theorem plane_strict39 [IsAlgClosed K] (R : Test K) (f : V K)
    (rd : Ready a η J R f) (hr : Fintype.card I = 39)
    (ind : Independent u v) (ha : finrank K (A2 a η J u v) ≤ 15)
    (om : omitted a η J u v = ∅) : finrank K (D2 a η J u v) ≤ 10 := by
  let G := rowPairs a η J u v
  let L := bothRows a η J u v
  let x := u ᵥ* J
  let y := v ᵥ* J
  have hi := rows_inj J R rd.core.hR
  have xn : x ≠ 0 := fun h => ind.nx (hi (h.trans (map_zero _).symm))
  have out : y ∉ Submodule.span K {x} := by
    intro h
    obtain ⟨t,ht⟩ := Submodule.mem_span_singleton.mp h
    apply ind.out
    exact Submodule.mem_span_singleton.mpr ⟨t,hi (by rw [map_smul];exact ht)⟩
  obtain ⟨s,t,wide⟩ := wide_choice39 _ _ _ _ _ R rd.core hr ind ha om
  obtain ⟨bound,cap⟩ := skew_dimension G x y xn out s t wide
  have sub : L.range ≤ (skew G x y).ker := image_sub _ _ _ _ _ rd.core.hη
  have le : finrank K L.range ≤ 3 * finrank K G := (Submodule.finrank_mono sub).trans cap
  have loss := rows_ker a η J u v
  rw [om,Set.ncard_empty] at loss
  change finrank K L.ker ≤ 0 at loss
  have dim := LinearMap.finrank_range_add_finrank_ker (K := K) (V := ↥(D2 a η J u v))
    (V₂ := V K →ₗ[K] G) L
  change finrank K L.range + finrank K L.ker = finrank K (D2 a η J u v) at dim
  by_contra! large
  have bad : ¬ NoPairZero G := fun h => by have := pair_dim G h;omega
  unfold NoPairZero at bad
  push Not at bad
  obtain ⟨p,c,d,nz,rel,pn⟩ := bad
  let w := c • u+d • v
  have wn : w ≠ 0 := ind.combo c d nz
  have un : c • x+d • y ≠ 0 := by
    have he : J.vecMulLinear w = c • x+d • y := by unfold w;rw [map_add,map_smul,map_smul];rfl
    intro h
    exact wn (hi (he.trans (h.trans (map_zero _).symm)))
  have sd : finrank K (coordinateHyperplane (c • x+d • y)) = 3 := by
    have e := hyper_dim _ un
    omega
  let S := {i | word a η J w i = 0}
  have mn : word a η J w ≠ 0 := fun e =>
    wn (word_injective _ _ _ rd.core.hη hi (e.trans (map_zero _).symm))
  have small := Length39.core_bound a η J R rd.core rd.nonzero hr S _ ⟨w,rfl⟩ mn (fun _ h => h)
  have h : finrank K L.range ≤ 10 := small_intersection p _ sd L.range sub (skew_mem p x y c d nz rel) pn _ small
    (simple_support a η J u v p pn c d rel) (by omega)
  omega

variable (t : P3 K)

theorem plane_estimate39 (h : Slice a η J u v t) (R : Test K) (fr : Frame a η J R)
    (hr : Fintype.card I = 39) (hz : finrank K (Z3 a η J) ≤ 3) :
    26 ≤ finrank K (A2 a η J u v) + finrank K (D2 a η J u v) := by
  have ho : M3 a η J * B0 a η ≤ coordinateOrthogonal a.toCoefficients.gamma.range := by
    apply le_trans _ (a.restricted_product_le_orthogonal (coordinateHyperplane η))
    rw [mul_comm,mul_le_iff_le_conductor]
    exact (M_sub a η J).trans ((mul_le_iff_le_conductor _ _ _).mp (by rw [mul_comm]))
  have he := two_direction a.toCoefficients.gamma.range (B0 a η)
    (word a η J t) (word a η J u) (word a η J v) h.unit
    (by rw [slice_span a η J u v t h]; exact ho)
  have hb : finrank K (B0 a η) = 12 := by
    have hf : finrank K (coordinateHyperplane η) = 3 := by
      have hd := hyper_dim η fr.hη
      omega
    rw [B0,a.finrank_betaInto,hf,Fintype.card_fin]
  rw [slice_span a η J u v t h,a.finrank_range_gamma,Fintype.card_fin,hb,hr] at he
  change 2 * (4*4) + 3 * 12 ≤ 39 + finrank K (A2 a η J u v) +
    finrank K (D2 a η J u v) + finrank K (Z3 a η J) at he
  omega

theorem too_small39 [IsAlgClosed K] (rect : RectBound K 3 33) (R : Test K) (f : V K) (rd : Ready a η J R f)
    (hr : Fintype.card I = 39) (hz : finrank K (Z3 a η J) ≤ 3) (ind : Independent u v)
    (ha : finrank K (A2 a η J u v) ≤ 14) :
    False := by
  obtain ⟨t,h⟩ := slice_exists a η J u v rd.core.h1 ind
  have lo := plane_estimate39 a η J u v t h R rd.core hr hz
  have hk := Small.plane_missing rect rd hr _ (omitted_same a η J u v t h rd.core.h1)
  have reg : NoPairZero (rowPairs a η J u v) := pair_regular a η J u v R rd.core ind ha
  have cap := pair_dim _ reg
  have hnot : v ᵥ* J ∉ Submodule.span K {u ᵥ* J} := by
    intro he
    obtain ⟨c,hc⟩ := Submodule.mem_span_singleton.mp he
    apply ind.out
    apply Submodule.mem_span_singleton.mpr
    exact ⟨c,rows_inj J R rd.core.hR (by rw [map_smul]; exact hc)⟩
  have upper := skew_bound _ reg (u ᵥ* J) (v ᵥ* J) hnot
  have sub := image_sub a η J u v rd.core.hη
  have le := Submodule.finrank_mono sub
  have loss := rows_ker a η J u v
  have dim := LinearMap.finrank_range_add_finrank_ker (K := K) (V := ↥(D2 a η J u v))
    (V₂ := V K →ₗ[K] rowPairs a η J u v) (bothRows a η J u v)
  have strict : finrank K (bothRows a η J u v).range ≤ 8 := by
    by_contra! hlarge
    have hd : finrank K (skew (rowPairs a η J u v) (u ᵥ* J) (v ᵥ* J)).ker ≤
        finrank K (bothRows a η J u v).range := by omega
    have he := Submodule.eq_of_le_of_finrank_le (K := K)
      (V := V K →ₗ[K] rowPairs a η J u v) sub hd
    have empty := if_full a η J u v R f rd reg (by omega) he
    rw [empty,Set.ncard_empty] at loss
    omega
  omega


theorem plane_alternative [IsAlgClosed K] (rect : RectBound K 3 33)
    (R : Test K) (f : V K) (rd : Ready a η J R f)
    (hr : Fintype.card I = 39) (hz : finrank K (Z3 a η J) ≤ 3) (ind : Independent u v) :
    16 ≤ finrank K (A2 a η J u v) ∨
      (finrank K (A2 a η J u v) = 15 ∧ (omitted a η J u v).Nonempty) := by
  by_cases h : 16 ≤ finrank K (A2 a η J u v)
  · exact Or.inl h
  have lo : ¬finrank K (A2 a η J u v) ≤ 14 := too_small39 a η J u v rect R f rd hr hz ind
  have eq : finrank K (A2 a η J u v) = 15 := by omega
  refine Or.inr ⟨eq,Set.nonempty_iff_ne_empty.mpr ?_⟩
  intro empty
  obtain ⟨t,sl⟩ := slice_exists a η J u v rd.core.h1 ind
  have base := plane_estimate39 a η J u v t sl R rd.core hr hz
  have hi := plane_strict39 a η J u v R f rd hr ind eq.le empty
  omega

end
end Length39.Three

#print axioms Length39.Three.plane_alternative
