module

public import FullRows

@[expose] public section

/-! If the full physical conductor has dimension six, every projected
three-space contains a row with surjective evaluation. -/
namespace Square39.Full
open MMRank Module Projection44 Matrix
noncomputable section
variable {K I : Type*} [Field K] [Fintype I]

def rowEval (u : V K) : M4 K →ₗ[K] V K := vecMulBilin K K u
variable (a : Square K I) (η : V K) (J : Chart K)

abbrev evalH (u : V K) := (rowEval u).domRestrict (Rank344.Phys a η)
abbrev vanished (u : P3 K) := space a η ⊓ (onRow (u ᵥ* J)).ker

theorem row_dimension (R : Test K) (fr : Frame a η J R) (u : P3 K) (hu : u ≠ 0) :
    16 + finrank K (vanished a η J u) = finrank K (space a η) := by
  let S := space a η
  let g := (onRow (u ᵥ* J)).domRestrict S
  have eq : g.ker.map S.subtype = vanished a η J u := by
    ext Q
    constructor
    · rintro ⟨q,hq,rfl⟩
      exact ⟨q.property,hq⟩
    · rintro ⟨hs,hk⟩
      exact ⟨⟨Q,hs⟩,hk,rfl⟩
  let _ : AddCommGroup S := Submodule.addCommGroup (R := K) (M := PhysMap K) S
  have h := LinearMap.finrank_range_add_finrank_ker (K := K) (V := ↥S) (V₂ := M4 K) g
  have ht : g.range = ⊤ := (LinearMap.range_domRestrict _ _).trans (onto_row a η J R fr u hu)
  rw [ht,finrank_top,show finrank K (M4 K) = 16 by simp [M4,Module.finrank_matrix],
    ← Submodule.finrank_map_subtype_eq S g.ker,eq] at h
  exact h

omit [Fintype I] in
theorem row_sep_lower (u : V K) (H : Submodule K (M4 K))
    (T : Submodule K (PhysMap K)) (hη : η ≠ 0)
    (line : ∀ C, u ᵥ* C = 0 → separableMap matrixTracePairing η C ∈ T)
    (all : ∀ C ∈ H, u ᵥ* C = 0 → ∀ θ : V K, separableMap matrixTracePairing θ C ∈ T) :
    12 + 3 * finrank K ((rowEval u).domRestrict H).ker ≤ finrank K T := by
  let X := (rowEval u).ker
  let b := (matrixTracePairing (K := K) (P := Fin 4) (S := Fin 4)).comp X.subtype
  have inj : Function.Injective b := fun _ _ he => Subtype.ext (matrixTracePairing_injective he)
  let L := H.comap X.subtype
  have ev : L.map X.subtype = ((rowEval u).domRestrict H).ker.map H.subtype := by
    ext C
    constructor
    · rintro ⟨Y,hY,rfl⟩
      exact ⟨⟨Y.val,hY⟩,Y.property,rfl⟩
    · rintro ⟨Y,hY,rfl⟩
      exact ⟨⟨Y.val,hY⟩,Y.property,rfl⟩
  have dim : finrank K L = finrank K ((rowEval u).domRestrict H).ker := by
    rw [← Submodule.finrank_map_subtype_eq X L,ev,Submodule.finrank_map_subtype_eq]
  have hl : ∀ x, separableMap b η x ∈ T := fun x => line x.val x.property
  have ha : ∀ x ∈ L, ∀ θ, separableMap b θ x ∈ T := fun x hx => all x.val hx x.property
  have cap := finrank_le_of_separable_maps_and_line b inj L T η hη hl ha
  rw [dim,Fintype.card_fin] at cap
  have hr := (rowEval u).finrank_range_add_finrank_ker
  have hb := (rowEval u).range.finrank_le
  rw [show finrank K (M4 K) = 16 by simp [M4,Module.finrank_matrix]] at hr
  rw [show finrank K (V K) = 4 by simp [V]] at hb
  have hX : 12 ≤ finrank K X := by unfold X; omega
  exact (Nat.add_le_add_right hX _).trans cap

theorem vanish_lower (R : Test K) (fr : Frame a η J R) (u : P3 K) :
    12 + 3 * finrank K (evalH a η (u ᵥ* J)).ker ≤
      finrank K ↥(vanished a η J u ⊓ negligible η (Rank344.Phys a η) : Submodule K (PhysMap K)) := by
  apply row_sep_lower η (u ᵥ* J) _ _ fr.hη
  · intro C h
    refine ⟨⟨a.trace_separable_mem_physicalContractionSpan η C,?_⟩,(negligible_iff _ _ _).mpr ?_⟩
    · apply LinearMap.mem_ker.mpr
      rw [sep_row,h,vecMulVec_zero]
    · intro x _
      exact Submodule.smul_mem _ (matrixTracePairing C x) (Submodule.subset_span (Set.mem_singleton η))
  · intro C hc h θ
    refine ⟨⟨a.conductorPhysicalSpace_separable_mem η fr.hη Set.univ (by intros; trivial) C hc θ,?_⟩,(negligible_iff _ _ _).mpr ?_⟩
    · apply LinearMap.mem_ker.mpr
      rw [sep_row,h,vecMulVec_zero]
    · intro x hx
      have hz : matrixTracePairing C x = 0 :=
        DFunLike.congr_fun (LinearMap.mem_ker.mp hx) ⟨C,hc⟩
      change matrixTracePairing C x • θ ∈ _
      rw [hz,zero_smul]
      exact Submodule.zero_mem _

theorem vanish_two (R : Test K) (fr : Frame a η J R)
    (hd : finrank K (Rank344.Phys a η) ≤ 6) :
    ∃ u : P3 K, u ≠ 0 ∧
      30 + 3 * finrank K (evalH a η (u ᵥ* J)).ker ≤ finrank K (space a η) := by
  have mem0 (i : I) : contraction a η (1 : M4 K) i ∈ space a η := by
    have e : contraction a η (1 : M4 K) i = gen a η i := by
      apply LinearMap.ext
      intro T
      change a.toCoefficients.physicalContraction η i (T*1) = _
      rw [Matrix.mul_one]
    rw [e]
    exact member a η i
  have h := line_kernel_small a η 1 fr.hη fr.hreg 1 (Matrix.one_mul _) fr.hnz
    (space a η) mem0
  rw [Fintype.card_fin] at h
  obtain ⟨i,j,ind⟩ := outside_pair a η _ hd h
  let g : P3 K →ₗ[K] K × K :=
    ((LinearMap.proj i).prod (LinearMap.proj j)).comp (word a η J)
  have hn : g.ker ≠ ⊥ := LinearMap.ker_ne_bot_of_finrank_lt (by
    simp [Module.finrank_prod,P3])
  obtain ⟨u,hu,hu0⟩ := g.ker.ne_bot_iff.mp hn
  have mem (l : I) (hl : word a η J u l = 0) :
      gen a η l ∈ vanished a η J u := by
    refine ⟨member a η l,?_⟩
    apply LinearMap.mem_ker.mpr
    rw [contraction_row,hl,zero_smul]
  have hi := mem i (congrArg Prod.fst (LinearMap.mem_ker.mp hu))
  have hj := mem j (congrArg Prod.snd (LinearMap.mem_ker.mp hu))
  have extra := Rank38.rank_two_extra (vanished a η J u) (negligible η (Rank344.Phys a η)) _ _ hi hj ind
  have lower := vanish_lower a η J R fr u
  have size := row_dimension a η J R fr u hu0
  have hsum := (Nat.add_le_add_right lower 2).trans extra
  refine ⟨u,hu0,?_⟩
  rw [← size]
  exact le_trans (by omega : 30 + 3 * finrank K (evalH a η (u ᵥ* J)).ker ≤ 16 + (12 + 3 * finrank K (evalH a η (u ᵥ* J)).ker + 2)) (Nat.add_le_add_left hsum 16)


theorem some_row (R : Test K) (fr : Frame a η J R) (hr : Fintype.card I = 38)
    (he : finrank K (Rank344.E a η) = 6) :
    ∃ u : P3 K, u ≠ 0 ∧ Function.Surjective (evalH a η (u ᵥ* J)) := by
  have dim := (Rank344.dim_phys a η).trans he
  obtain ⟨u,hu,le⟩ := vanish_two a η J R fr dim.le
  have cap := a.toCoefficients.finrank_physicalContractionSpan_le η Set.univ
  rw [Set.ncard_univ,Nat.card_eq_fintype_card,hr] at cap
  change finrank K (space a η) ≤ 38 at cap
  have hi := le.trans cap
  have size := (evalH a η (u ᵥ* J)).finrank_range_add_finrank_ker
  rw [dim] at size
  have high := (evalH a η (u ᵥ* J)).range.finrank_le
  have four : finrank K (V K) = 4 := by simp [V]
  refine ⟨u,hu,LinearMap.range_eq_top.mp (Submodule.eq_top_of_finrank_eq ?_)⟩
  rw [four] at high ⊢
  omega

end
end Square39.Full
