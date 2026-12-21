module

public import WideEvaluation

@[expose] public section

/-! Two independent generators can be killed by a common row. This
improves the one-row count by two dimensions at that row. -/
namespace Rank38
open MMRank Module Projection44 Matrix
noncomputable section
variable {K I : Type*} [Field K] [Fintype I]

omit [Fintype I] in
theorem rank_two_extra {X : Type*} [AddCommGroup X] [Module K X] [FiniteDimensional K X]
    (T L : Submodule K X) (x y : X) (hx : x ∈ T) (hy : y ∈ T)
    (ind : ∀ c d : K, c • x + d • y ∈ L → c = 0 ∧ d = 0) :
    finrank K ↥(T ⊓ L : Submodule K X) + 2 ≤ finrank K T := by
  let S := T ⊓ L
  have h1 : x ∉ S := fun h => one_ne_zero (ind 1 0 (by simpa using h.2)).1
  have h2 : y ∉ S ⊔ Submodule.span K {x} := by
    intro h
    obtain ⟨z,hz,_,hm,e⟩ := Submodule.mem_sup.mp h
    obtain ⟨c,rfl⟩ := Submodule.mem_span_singleton.mp hm
    apply (one_ne_zero : (1 : K) ≠ 0)
    refine (ind (-c) 1 ?_).2
    rw [one_smul,← e,neg_smul,add_comm,add_neg_cancel_right]
    exact hz.2
  have sub : (S ⊔ Submodule.span K {x}) ⊔ Submodule.span K {y} ≤ T :=
    sup_le (sup_le inf_le_left ((Submodule.span_singleton_le_iff_mem _ _).mpr hx))
      ((Submodule.span_singleton_le_iff_mem _ _).mpr hy)
  have h := Submodule.finrank_mono sub
  rw [Submodule.finrank_sup_span_singleton h2,Submodule.finrank_sup_span_singleton h1] at h
  exact h

def rowEval (u : P3 K) : Chart K →ₗ[K] V K := vecMulBilin K K u

variable (a : Square K I) (η : V K) (J : Chart K)

abbrev evalH (u : P3 K) := (rowEval u).domRestrict (projected a η J)
abbrev vanished (u : P3 K) := restricted a η J ⊓ (onRow u).ker

theorem row_dimension (R : Test K) (fr : Frame a η J R) (u : P3 K) (hu : u ≠ 0) :
    16 + finrank K (vanished a η J u) = finrank K (restricted a η J) := by
  let S := restricted a η J
  let g := (onRow u).domRestrict S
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
theorem row_sep_lower (u : P3 K) (H : Submodule K (Chart K))
    (T : Submodule K (PhysMap K)) (hη : η ≠ 0)
    (line : ∀ C, u ᵥ* C = 0 → separableMap matrixTracePairing η C ∈ T)
    (all : ∀ C ∈ H, u ᵥ* C = 0 → ∀ θ : V K, separableMap matrixTracePairing θ C ∈ T) :
    8 + 3 * finrank K ((rowEval u).domRestrict H).ker ≤ finrank K T := by
  let X := (rowEval u).ker
  let b := (matrixTracePairing (K := K) (P := Fin 3) (S := Fin 4)).comp X.subtype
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
  rw [show finrank K (Chart K) = 12 by simp [Chart,Module.finrank_matrix]] at hr
  rw [show finrank K (V K) = 4 by simp [V]] at hb
  have hX : 8 ≤ finrank K X := by unfold X; omega
  exact (Nat.add_le_add_right hX _).trans cap

theorem vanish_lower (R : Test K) (fr : Frame a η J R) (u : P3 K) :
    8 + 3 * finrank K (evalH a η J u).ker ≤
      finrank K ↥(vanished a η J u ⊓ negligible η (projected a η J) : Submodule K (PhysMap K)) := by
  apply row_sep_lower η u _ _ fr.hη
  · intro C h
    refine ⟨⟨all_separated a η J R fr.hR C,?_⟩,(negligible_iff _ _ _).mpr ?_⟩
    · apply LinearMap.mem_ker.mpr
      rw [sep_row,h,vecMulVec_zero]
    · intro x _
      exact Submodule.smul_mem _ (matrixTracePairing C x) (Submodule.subset_span (Set.mem_singleton η))
  · intro C hc h θ
    refine ⟨⟨all_directions a η J fr.hη C hc θ,?_⟩,(negligible_iff _ _ _).mpr ?_⟩
    · apply LinearMap.mem_ker.mpr
      rw [sep_row,h,vecMulVec_zero]
    · intro x hx
      have hz : matrixTracePairing C x = 0 :=
        DFunLike.congr_fun (LinearMap.mem_ker.mp hx) ⟨C,hc⟩
      change matrixTracePairing C x • θ ∈ _
      rw [hz,zero_smul]
      exact Submodule.zero_mem _

theorem row_cap (R : Test K) (fr : Frame a η J R) (u : P3 K) (hu : u ≠ 0) :
    24 + 3 * finrank K (evalH a η J u).ker ≤ finrank K (restricted a η J) := by
  have h := (vanish_lower a η J R fr u).trans (Submodule.finrank_mono inf_le_left)
  have hs := row_dimension a η J R fr u hu
  rw [← hs]
  simpa only [← Nat.add_assoc] using Nat.add_le_add_left h 16

theorem vanish_two (R : Test K) (fr : Frame a η J R)
    (hd : finrank K (projected a η J) ≤ 5) :
    ∃ u : P3 K, u ≠ 0 ∧
      26 + 3 * finrank K (evalH a η J u).ker ≤ finrank K (restricted a η J) := by
  have h := line_kernel_small a η J fr.hη fr.hreg R fr.hR fr.hnz
    (restricted a η J) (member a η J)
  rw [Fintype.card_fin] at h
  obtain ⟨i,j,ind⟩ := outside_pair a η J _ hd h
  let g : P3 K →ₗ[K] K × K :=
    ((LinearMap.proj i).prod (LinearMap.proj j)).comp (word a η J)
  have hn : g.ker ≠ ⊥ := LinearMap.ker_ne_bot_of_finrank_lt (by
    simp [Module.finrank_prod,P3])
  obtain ⟨u,hu,hu0⟩ := g.ker.ne_bot_iff.mp hn
  have mem (l : I) (hl : word a η J u l = 0) :
      contraction a η J l ∈ vanished a η J u := by
    refine ⟨member a η J l,?_⟩
    apply LinearMap.mem_ker.mpr
    rw [contraction_row,hl,zero_smul]
  have hi := mem i (congrArg Prod.fst (LinearMap.mem_ker.mp hu))
  have hj := mem j (congrArg Prod.snd (LinearMap.mem_ker.mp hu))
  have extra := rank_two_extra (vanished a η J u) (negligible η (projected a η J)) _ _ hi hj ind
  have lower := vanish_lower a η J R fr u
  have size := row_dimension a η J R fr u hu0
  have hsum := (Nat.add_le_add_right lower 2).trans extra
  refine ⟨u,hu0,?_⟩
  rw [← size]
  exact le_trans (by omega : 26 + 3 * finrank K (evalH a η J u).ker ≤ 16 + (8 + 3 * finrank K (evalH a η J u).ker + 2)) (Nat.add_le_add_left hsum 16)

theorem restricted_cap [Infinite K] (R : Test K) (f : V K) (rd : Ready a η J R f)
    (hr : Fintype.card I = 37) :
    finrank K (restricted a η J) + finrank K (D3 a η J) ≤ 36 := by
  have fr := rd.core
  have hd := (size_bound a η J rd.nonzero R fr hr).2.1
  obtain ⟨m,hm,hspan⟩ := fourth a η J fr.hη (rows_inj J R fr.hR)
  have ht := finrank_range_add_le_of_injective (tests a η J) (enlarged a η J m).range.subtype
    (enlarged a η J m).range.subtype_injective
  rw [tests_range,Module.finrank_fintype_fun_eq_card] at ht
  have hi := enlarged_cap a η J fr.hη m hm
  have size := enlarged_size a η J m hspan
  omega

end
end Rank38
