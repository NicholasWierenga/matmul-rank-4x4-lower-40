module

public import SeparatedDrop40

@[expose] public section

/-! Distinct defect lines make at least six lifts along a pencil of centers. On a live second row these lifts account for every evaluation at the rank drop. -/
namespace Length39.Four
open Matrix Module MMRank Projection44 Rank38 Square39 Moving39 Rank344 Five39 High39
open High39.Last High39.Growth
noncomputable section
variable {K I : Type*} [Field K] [Fintype I]
variable {a : Square K I} {η : V K} {S : Set (V K)} {f g r s v : V K}


open Length39.Section
variable {D : Submodule K (Maps K)}

theorem pencil_six [Infinite K] (J : Jump a η S 4 v) (P : Submodule K (V K))
    (hf : f ∈ S) (hg : g ∈ S) (fp : f ∈ P) (gp : g ∈ P)
    (diff : valueAt a η v f ≠ valueAt a η v g) :
    6 ≤ finrank K (pool a η (S ∩ (P : Set (V K)))) := by
  let T := S ∩ (P : Set (V K))
  let Q := globalDefect a η
  let _ : AddCommGroup Q.range := Submodule.addCommGroup (R:=K) (M:=V K →ₗ[K] QuotB a η) _
  have many : 2 ≤ finrank K (valueSpan Q v T) := by
    by_contra! low
    have eq (x : V K) (hx : x ∈ T) : valueAt a η v x = valueSpan Q v T :=
      Submodule.eq_of_le_of_finrank_le (in_values hx)
        ((Nat.le_of_lt_succ low).trans_eq (J.band.values_dim x hx.1).symm)
    exact diff ((eq f ⟨hf,fp⟩).trans (eq g ⟨hg,gp⟩).symm)
  have big := J.band.model.start P (by rw [span_shift];exact many)
  rw [span_shift] at big
  have size := size_shift Q T ⟨f,hf,fp⟩
  have core : finrank K Q.ker = 3 := by
    unfold Q
    rw [global_ker J.window.prep.hη]
    exact Nat.add_right_cancel J.core
  exact (show ∀ a b c d : ℕ, 2 ≤ a → 6 + a ≤ b → b + c = d + 5 → c = 3 → 6 ≤ d by omega)
    _ _ _ _ many big size core

theorem incident_in {T : Set (V K)} (r : V K) (orth : ∀ f ∈ T, f ⬝ᵥ r = 0) :
    pool a η T ≤ (B0 a η).comap (LinearMap.mulLeft K (words a η r)) := by
  apply iSup_le
  intro g z hz
  exact (Submodule.Quotient.mk_eq_zero (B0 a η)).mp (hz r (orth g.val g.property))

theorem pool_mono {T : Set (V K)} (sub : T ⊆ S) : pool a η T ≤ pool a η S :=
  iSup_le fun g => fibre_in _ _ (sub g.property)

theorem pool_values {T : Set (V K)} (fixed : Settled a η S D)
    (sub : T ⊆ S) (orth : ∀ g ∈ T, g ⬝ᵥ r = 0)
    (b : V K) (z : I → K) (hz : z ∈ pool a η T) :
    block a η z r *ᵥ b ∈ (evalAt D r).range := by
  let F := ((mulVecBilin K K).flip b).comp ((block a η).flip r)
  have le : pool a η T ≤ (evalAt D r).range.comap F := by
    apply iSup_le
    intro g
    rw [global_fibre]
    intro y hy
    obtain ⟨L,hL,e⟩ := (fixed _ (sub g.property)).ge (projected_in hy b)
    exact ⟨⟨L,hL⟩,DFunLike.congr_fun e ⟨r,orth _ g.property⟩⟩
  exact le hz

abbrev commonRows (r s : V K) : Submodule K (V K) :=
  coordinateHyperplane r ⊓ coordinateHyperplane s

abbrev pairPool (a : Square K I) (η : V K) (S : Set (V K)) (r s : V K) :=
  pool a η (S ∩ (commonRows r s : Set (V K)))

namespace FixedJump
variable (A : FixedJump a η S v D)
include A

theorem cover_at [Infinite K] (hf : f ∈ S) (hg : g ∈ S)
    (rf : f ⬝ᵥ r = 0) (rg : g ⬝ᵥ r = 0) (rn : r ≠ 0)
    (sf : f ⬝ᵥ s = 0) (sg : g ⬝ᵥ s = 0) (live : Live a η s)
    (diff : valueAt a η v f ≠ valueAt a η v g)
    (drop : 2 ≤ finrank K (rowQ a η f ⟨r,rf⟩).ker)
    (z : I → K) (hz : z ∈ pool a η (atRow S r)) :
    ∃ y ∈ pairPool a η S r s, words a η r * y = words a η r * z := by
  let N := pool a η (atRow S r)
  let T := S ∩ (commonRows r s : Set (V K))
  let Y := pool a η T
  let M := LinearMap.mulLeft K (words a η r)
  have cast (b : V K) (rb : b ⬝ᵥ r = 0) (sb : b ⬝ᵥ s = 0) : b ∈ commonRows r s :=
    ⟨(dotProduct_comm r b).trans rb,(dotProduct_comm s b).trans sb⟩
  have big : 6 ≤ finrank K Y := pencil_six A.jump _ hf hg (cast _ rf sf) (cast _ rg sg) diff
  have inc : Y ≤ N := pool_mono (fun _ h => ⟨h.1,h.2.1⟩)
  have small : finrank K (N.map M) ≤ 6 := incident_image A.jump.window A.fields.fixed hf
    ⟨r,rf⟩ drop
  have inj : Function.Injective (M.domRestrict Y) := by
    apply (injective_iff_map_eq_zero _).mpr
    intro y h
    have inB : words a η s * y.val ∈ B0 a η :=
      incident_in (T:=T) s (fun u hu => (dotProduct_comm u s).trans hu.2.2) y.property
    have zero : words a η r * (words a η s * y.val) = 0 := by
      rw [mul_left_comm,show words a η r * y.val = 0 from h,mul_zero]
    have wn : words a η r ≠ 0 := fun e =>
      rn (words_injective a η A.jump.window.prep.hη (e.trans (map_zero _).symm))
    have sy := (A.jump.window.prep.hnz _ (words_mem _ _ r) _ inB zero).resolve_left wn
    apply Subtype.ext
    funext i
    exact (mul_eq_zero.mp (congrFun sy i)).resolve_left (live i)
  have lo : 6 ≤ finrank K (Y.map M) := by
    rw [← LinearMap.range_domRestrict,LinearMap.finrank_range_of_inj inj]
    exact big
  have eq := Submodule.eq_of_le_of_finrank_le (Submodule.map_mono inc) (small.trans lo)
  exact eq.ge ⟨z,hz,rfl⟩

end FixedJump

end
end Length39.Four
