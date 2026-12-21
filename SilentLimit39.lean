module

public import Silent39

@[expose] public section

/-! A projected first conductor with identically zero matrices
has dimension at most one. Its own product support is ample,
and a two-space must grow by at least three. -/
namespace Length39
open Matrix Module MMRank Projection44 Rank38 Square39 Moving39 Rank344 Five39 High39
noncomputable section
variable {K I : Type*} [Field K] [Fintype I]
variable {a : Square K I} {η : V K} {J : Chart K} {u : P3 K}
variable {S : Set (V K)} {f g r s : V K}
variable {R : Test K} {n : ℕ}


theorem silent_support (fr : Frame a η J R)
    (D : Submodule K (I → K)) (pos : D ≠ ⊥) (sub : M3 a η J * D ≤ silent a J) :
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
    have live : w ∈ silent a J := sub (le_mul_of_one_mem _ _ fr.h1 hw)
    have prod : word a η J u * w ∈ silent a J := sub (Submodule.mul_mem_mul ⟨u,rfl⟩ hw)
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
    have dz := (silent_regular fr _ hm _ prod zero).resolve_left mn
    exact nn ((silent_regular fr _ (M_sub _ _ _ (show word a η J u ∈ M3 a η J from ⟨u,rfl⟩))
      _ live dz).resolve_left wn)
  have le := Submodule.finrank_map_le J.mulVecLin L
  rw [sur,finrank_top,finrank_fintype_fun_eq_card,Fintype.card_fin] at le
  exact le

theorem silent_growth [Infinite K] (fr : Frame a η J R)
    (safe : safeAmple (pts a η) J) (D : Submodule K (I → K)) (hd : 2 ≤ finrank K D)
    (sub : M3 a η J * D ≤ silent a J) :
    finrank K D + 3 ≤ finrank K (M3 a η J * D) := by
  have hi := word_injective a η J fr.hη (rows_inj J R fr.hR)
  have pos : D ≠ ⊥ := Submodule.one_le_finrank_iff.mp (by omega)
  have h := silent_support fr D pos sub
  obtain ⟨A,hA,ha,off⟩ := safe _ h
  have hv (u : P3 K) (i : I) : word a η J u i = u ⬝ᵥ evaluatedAt a η J i := by
    rw [value,evaluatedAt,dotProduct_mulVec u J]
  have nze : ∀ m ∈ M3 a η J, ∀ y ∈ M3 a η J * D, m*y = 0 → m = 0 ∨ y = 0 :=
    fun _ hx _ hy => silent_regular fr _ (M_sub a η J hx) _ (sub hy)
  have le : D ≤ M3 a η J * D := le_mul_of_one_mem _ _ fr.h1
  exact strict_second _ _ ha off _ hi hv fr.h1 D hd (fun _ h => hA h)
    (fun m hm y hy => nze m hm y (le hy)) nze

theorem silent_limit [Infinite K] (fr : Frame a η J R) (safe : safeAmple (pts a η) J)
    (zero : ∀ d : D3 a η J, raw a η J d = 0) : finrank K (D3 a η J) ≤ 1 := by
  by_contra! big
  have sub := silent_product zero
  have low := silent_growth fr safe _ big sub
  have high := (Submodule.finrank_mono sub).trans (silent_four fr.hR)
  omega

end
end Length39
#print axioms Length39.silent_limit
