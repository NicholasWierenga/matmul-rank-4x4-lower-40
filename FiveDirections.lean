module

public import RowData

@[expose] public section

/-! If every evaluation kernel has dimension at most two, five
distinct good kernel directions cannot arise in dimension four. -/
namespace Five39
open MMRank Module Projection44 Rank344 Rank38 Square39
noncomputable section
variable {K X U S F Z : Type*} [Field K]
  [AddCommGroup X] [Module K X] [FiniteDimensional K X]
  [AddCommGroup U] [Module K U] [FiniteDimensional K U]
  [AddCommGroup S] [Module K S] [FiniteDimensional K S]
  [AddCommGroup F] [Module K F] [AddCommGroup Z] [Module K Z]
variable (B : Z →ₗ[K] U →ₗ[K] S →ₗ[K] F) (M : U →ₗ[K] X →ₗ[K] S)

namespace RowData
section
variable (m : RowData B M)
include m

theorem directions [Infinite K] (missing : ∀ u, goodAt B u → ¬Function.Injective (M u)) : Nonempty (Directions B M) := by
  let L : Set (Submodule K X) := {P | ∃ u, goodAt B u ∧ P = (M u).ker}
  have low (P : L) : finrank K P.val = 1 := by
    obtain ⟨u,h,e⟩ := P.property
    rw [e]
    have high : finrank K (M u).ker ≤ 1 := good_small B M m u h
    have low := Submodule.one_le_finrank_iff.mpr
      (show (M u).ker ≠ ⊥ from fun he => missing u h (LinearMap.ker_eq_bot.mp he))
    exact le_antisymm high low
  have gen (P : L) : ∃ x ∈ P.val, x ≠ 0 := by
    apply P.val.ne_bot_iff.mp
    intro he
    have h := low P
    rw [he,finrank_bot] at h
    contradiction
  choose g hg gn using gen
  have inf : L.Infinite := by
    intro h
    let _ := h.fintype
    have proper (P : L) : (M.flip (g P)).ker ≠ ⊤ := fun he =>
      gn P (m.inj ((LinearMap.ker_eq_top.mp he).trans (map_zero _).symm))
    obtain ⟨u,hu,ha⟩ := avoid B M m _ proper
    let P : L := ⟨(M u).ker,u,hu,rfl⟩
    exact ha P (hg P)
  let F := Set.Infinite.natEmbedding L inf
  choose u hu he using fun i : ℕ => (F i).property
  refine ⟨⟨u,fun i => g (F i),fun i => gn _,hu,?_,?_⟩⟩
  · intro i
    exact LinearMap.mem_ker.mp ((he i) ▸ hg (F i) : g (F i) ∈ (M (u i)).ker)
  · intro i j hne hz
    have hji : g (F j) ∈ (F i).val := by
      rw [he]
      exact LinearMap.mem_ker.mpr hz
    have eq (P : L) (hm : g (F j) ∈ P.val) : Submodule.span K {g (F j)} = P.val :=
      Submodule.eq_of_le_of_finrank_le ((Submodule.span_singleton_le_iff_mem _ _).mpr hm)
        (by rw [low,finrank_span_singleton (gn _)])
    exact hne (F.injective (Subtype.ext ((eq _ hji).symm.trans (eq _ (hg _)))))

end

variable {B : Z →ₗ[K] U →ₗ[K] S →ₗ[K] F} {M : U →ₗ[K] X →ₗ[K] S}
variable (m : RowData B M) (d : Directions B M)
include m d


omit [FiniteDimensional K X] in
theorem image_line (i : ℕ) : finrank K (M.flip (d.x i)).range = 1 := by
  have cap := (Submodule.finrank_mono (range_blocked (m.joint _) (d.same i))).trans (d.good i).2
  exact le_antisymm cap (range_pos B M m _ (d.nz i))

omit [FiniteDimensional K X] in
theorem image_single (i : ℕ) (w : U) (h : M w (d.x i) ≠ 0) :
    Submodule.span K {M w (d.x i)} = (M.flip (d.x i)).range :=
  Submodule.eq_of_le_of_finrank_le ((Submodule.span_singleton_le_iff_mem _ _).mpr ⟨w,rfl⟩)
    (by rw [image_line m d i,finrank_span_singleton h])

omit [FiniteDimensional K X] in
theorem live (i : ℕ) (w : U) (h : M w (d.x i) ≠ 0) :
    M w (d.x i) ∉ blocked B w := by
  intro he
  have sub : (M.flip (d.x i)).range ≤ blocked B w :=
    (image_single m d i w h).symm.le.trans ((Submodule.span_singleton_le_iff_mem _ _).mpr he)
  apply m.free _ (finrank_span_singleton h)
  intro v
  apply (Submodule.span_singleton_le_iff_mem _ _).mpr
  apply mem_blocked.mpr
  intro z
  change B z v (M.flip (d.x i) w) = 0
  rw [m.joint _ z v w]
  exact mem_blocked.mp (sub ⟨v,rfl⟩) z

omit [FiniteDimensional K X] in
theorem separate (i j : ℕ) (h : i ≠ j) (w : U) (hi : M w (d.x i) ≠ 0) :
    M w (d.x i) ∉ (M.flip (d.x j)).range := by
  intro he
  have sub : (M.flip (d.x i)).range ≤ (M.flip (d.x j)).range :=
    (image_single m d i w hi).symm.le.trans ((Submodule.span_singleton_le_iff_mem _ _).mpr he)
  exact live m d i (d.u j) (d.apart j i h.symm)
    (range_blocked (m.joint _) (d.same j) (sub ⟨d.u j,rfl⟩))

omit [FiniteDimensional K X] in
theorem outside_pair_span (i j k : ℕ) (h : i ≠ j) (ki : k ≠ i) (kj : k ≠ j) :
    d.x k ∉ pairSpan d i j := by
  intro he
  obtain ⟨_,hi,_,hj,e⟩ := Submodule.mem_sup.mp he
  obtain ⟨c,rfl⟩ := Submodule.mem_span_singleton.mp hi
  obtain ⟨r,rfl⟩ := Submodule.mem_span_singleton.mp hj
  have eq := d.same k
  rw [← e,map_add,map_smul,map_smul] at eq
  by_cases h0 : c = 0
  · rw [h0,zero_smul,zero_add] at eq
    have hr := (smul_eq_zero.mp eq).resolve_right (d.apart _ _ kj)
    apply d.nz k
    rw [← e,h0,hr,zero_smul,zero_smul,add_zero]
  apply separate m d i j h _ (d.apart _ _ ki)
  apply (Submodule.smul_mem_iff _ h0).mp
  rw [eq_neg_of_add_eq_zero_left eq]
  exact Submodule.neg_mem _ (Submodule.smul_mem _ _ ⟨d.u k,rfl⟩)

variable (bound : ∀ u : U, u ≠ 0 → finrank K (M u).ker ≤ 2)
include bound

theorem crossing (i j : ℕ) (he : i ≠ j) :
    ∃ w : U, w ≠ 0 ∧ M w (d.x i) = 0 ∧ M w (d.x j) = 0 ∧
      (M w).ker = pairSpan d i j ∧ ∀ k, k ≠ i → k ≠ j → M w (d.x k) ≠ 0 := by
  let C := M.flip (d.x i)
  let D := M.flip (d.x j)
  have two (k : ℕ) : finrank K (M.flip (d.x k)).ker = 2 := by
    have h := (M.flip (d.x k)).finrank_range_add_finrank_ker
    rw [image_line m d k,m.ud] at h
    omega
  have hn : C.ker ⊓ D.ker ≠ ⊥ := by
    intro e
    have h := Submodule.finrank_sup_add_finrank_inf_eq C.ker D.ker
    have hle := (C.ker ⊔ D.ker).finrank_le
    rw [e,finrank_bot,show finrank K C.ker = 2 from two i,show finrank K D.ker = 2 from two j] at h
    rw [m.ud] at hle
    omega
  obtain ⟨w,hw,hw0⟩ := (Submodule.ne_bot_iff _).mp hn
  have sub : pairSpan d i j ≤ (M w).ker :=
    sup_le ((Submodule.span_singleton_le_iff_mem _ _).mpr hw.1)
      ((Submodule.span_singleton_le_iff_mem _ _).mpr hw.2)
  have eq : (M w).ker = pairSpan d i j :=
    (Submodule.eq_of_le_of_finrank_le sub ((bound w hw0).trans_eq (pair_dimension d i j he).symm)).symm
  exact ⟨w,hw0,hw.1,hw.2,eq,fun k hi hj hz =>
    outside_pair_span m d i j k he hi hj (eq.le (LinearMap.mem_ker.mpr hz))⟩

theorem independent_three_images (i j k : ℕ) (he : i ≠ j) (hi : k ≠ i) (hj : k ≠ j)
    (w : U) (h1 : M w (d.x i) ≠ 0) (h2 : M w (d.x j) ≠ 0) (h3 : M w (d.x k) ≠ 0)
    (S' : Submodule K S) (m1 : M w (d.x i) ∈ S') (m2 : M w (d.x j) ∈ S')
    (m3 : M w (d.x k) ∈ S') : 3 ≤ finrank K S' := by
  let L := Submodule.span K {M w (d.x i)}
  let N := L ⊔ Submodule.span K {M w (d.x j)}
  have out : M w (d.x j) ∉ L := by
    rw [show L = _ from image_single m d i w h1]
    exact separate m d j i he.symm w h2
  have two : finrank K N = 2 := by
    rw [show N = L ⊔ _ from rfl,Submodule.finrank_sup_span_singleton out,
      show finrank K L = 1 from finrank_span_singleton h1]
  have out' : M w (d.x k) ∉ N := by
    intro hz
    obtain ⟨v,_,vi,vj,_,vt⟩ := crossing m d bound i j he
    have sub : N ≤ blocked B v := by
      unfold N L
      rw [image_single m d i w h1,image_single m d j w h2]
      exact sup_le (range_blocked (m.joint _) vi) (range_blocked (m.joint _) vj)
    have hline : (M.flip (d.x k)).range ≤ blocked B v :=
      (image_single m d k w h3).symm.le.trans ((Submodule.span_singleton_le_iff_mem _ _).mpr (sub hz))
    exact live m d k v (vt k hi hj) (hline ⟨v,rfl⟩)
  have sub : N ⊔ Submodule.span K {M w (d.x k)} ≤ S' :=
    sup_le (sup_le ((Submodule.span_singleton_le_iff_mem _ _).mpr m1)
      ((Submodule.span_singleton_le_iff_mem _ _).mpr m2)) ((Submodule.span_singleton_le_iff_mem _ _).mpr m3)
  have h := Submodule.finrank_mono sub
  rwa [Submodule.finrank_sup_span_singleton out',two] at h


omit d in
theorem some_injective [Infinite K] [FiniteDimensional K Z] [FiniteDimensional K F] : ∃ u, goodAt B u ∧ Function.Injective (M u) := by
  by_contra! missing
  obtain ⟨d⟩ := directions B M m missing
  obtain ⟨w,_,_,_,hk,live⟩ := crossing m d bound 0 1 (by decide)
  have low := independent_three_images m d bound 2 3 4 (by decide) (by decide) (by decide) w
    (live _ (by decide) (by decide)) (live _ (by decide) (by decide))
    (live _ (by decide) (by decide)) (M w).range ⟨_,rfl⟩ ⟨_,rfl⟩ ⟨_,rfl⟩
  have hi := dimension B M m
  have sz := (M w).finrank_range_add_finrank_ker
  rw [hk,pair_dimension d 0 1 (by decide)] at sz
  omega

end RowData
end
end Five39
