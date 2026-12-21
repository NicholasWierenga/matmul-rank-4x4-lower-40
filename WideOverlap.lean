module

public import FourPlanes

@[expose] public section

/-! A support condition weaker than intersection of every pair of
hyperplane complements. Here the complement of each hyperplane need
only span at least three dimensions. -/
namespace Square39
open Matrix Module MMRank Projection44
noncomputable section
variable {K I : Type*} [Field K] [Fintype I]
variable (a : Square K I)

open Rank38

def ample (p : I → V K) : Prop :=
  ∀ φ : V K →ₗ[K] K, φ ≠ 0 →
    3 ≤ finrank K (Submodule.span K (p '' {i | φ (p i) ≠ 0}))

omit [Fintype I] in
theorem ample_of_overlap (p : I → V K) (h : overlap p) : ample p := by
  intro φ hφ
  have top : Submodule.span K (p '' {i | φ (p i) ≠ 0}) = ⊤ := by
    by_contra hn
    obtain ⟨x,_,hx⟩ := IsConcreteLE.exists_of_lt (lt_top_iff_ne_top.mpr hn)
    obtain ⟨ψ,hψ,hs⟩ := Submodule.exists_le_ker_of_notMem hx
    obtain ⟨i,hi,hj⟩ := h φ ψ hφ (by intro hz;rw [hz] at hψ;exact hψ rfl)
    exact hj (hs (Submodule.subset_span ⟨i,hi,rfl⟩))
  rw [top,finrank_top]
  simp [V]

omit [Fintype I] in
theorem ample_test (p : I → V K) (h : ample p) (φ : V K →ₗ[K] K) (hn : φ ≠ 0)
    (F : Submodule K (V K)) (small : finrank K F ≤ 2) :
    ∃ i, φ (p i) ≠ 0 ∧ p i ∉ F := by
  by_contra! all
  have sub : Submodule.span K (p '' {i | φ (p i) ≠ 0}) ≤ F := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨i,hi,rfl⟩
    exact all i hi
  have hit := h φ hn
  have low := Submodule.finrank_mono sub
  omega

omit [Fintype I] in
theorem ample_unscale (p : I → V K) (c : I → K)
    (h : ample (fun i => c i • p i)) : ample p := by
  intro φ hn
  apply (h φ hn).trans
  apply Submodule.finrank_mono
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨i,hi,rfl⟩
  apply Submodule.smul_mem
  refine Submodule.subset_span ⟨i,?_,rfl⟩
  change φ (p i) ≠ 0
  intro h
  exact hi (by rw [map_smul,h,smul_zero])

theorem ample_active (η : V K) (J : Chart K) (R : Test K) (fr : Frame a η J R)
    (D : Submodule K (I → K)) (pos : D ≠ ⊥) (sub : M3 a η J * D ≤ B0 a η) :
    ample (fun i : {i | active D i} => pts a η i.val) := by
  intro φ hn
  obtain ⟨hm,mn⟩ := full_eval a η fr.hη φ hn
  let G := {i | active D i}
  let p := fun i : G => pts a η i.val
  let L := Submodule.span K (p '' {i | φ (p i) ≠ 0})
  have sur : L.map J.mulVecLin = ⊤ := by
    by_contra ht
    obtain ⟨x,_,hx⟩ := IsConcreteLE.exists_of_lt (lt_top_iff_ne_top.mpr ht)
    obtain ⟨ψ,hψ,hL⟩ := Submodule.exists_le_ker_of_notMem hx
    let u := (dotProductEquiv K (Fin 3)).symm ψ
    have eq (v : P3 K) : u ⬝ᵥ v = ψ v :=
      DFunLike.congr_fun ((dotProductEquiv K (Fin 3)).apply_symm_apply ψ) v
    have un : u ≠ 0 := fun z => hψ (by rw [← eq,z,zero_dotProduct])
    have wn : word a η J u ≠ 0 := fun z =>
      un (word_injective _ _ _ fr.hη (rows_inj _ _ fr.hR) (z.trans (map_zero _).symm))
    obtain ⟨w,hw,nn⟩ := D.ne_bot_iff.mp pos
    have live : w ∈ B0 a η := sub (le_mul_of_one_mem _ _ fr.h1 hw)
    have prod : word a η J u * w ∈ B0 a η := sub (Submodule.mul_mem_mul ⟨u,rfl⟩ hw)
    have zero : (φ ∘ pts a η) * (word a η J u * w) = 0 := by
      funext i
      change φ (pts a η i) * (word a η J u i * w i) = 0
      by_cases hi : φ (pts a η i) = 0
      · rw [hi,zero_mul]
      by_cases hw0 : w i = 0
      · rw [hw0,mul_zero,mul_zero]
      have mem : pts a η i ∈ L := Submodule.subset_span ⟨⟨i,⟨w,hw,hw0⟩⟩,hi,rfl⟩
      have e : ψ (J *ᵥ pts a η i) = 0 := hL (Submodule.mem_map_of_mem mem)
      rw [value,← dotProduct_mulVec,eq,e,zero_mul,mul_zero]
    have dz := (fr.hnz _ hm _ prod zero).resolve_left mn
    exact nn ((fr.hnz _ (M_sub _ _ _ (show word a η J u ∈ M3 a η J from ⟨u,rfl⟩))
      _ live dz).resolve_left wn)
  have le := Submodule.finrank_map_le J.mulVecLin L
  rw [sur,finrank_top,finrank_fintype_fun_eq_card,Fintype.card_fin] at le
  exact le

end
end Square39
