module

public import Highest40
public import RankMotion40

@[expose] public section

/-! Without a rank-one map, a generic chart has at most three independent symmetrizers. -/
namespace Length39.Four.Relations
open Module Matrix MMRank Projection44 Rank38 Square39 Moving39 Rank344 Five39 High39
open High39.Last
noncomputable section
variable {K : Type*} [Field K]

variable {H : Type*} [AddCommGroup H] [Module K H] [FiniteDimensional K H]
variable {T : H →ₗ[K] End K (V K)}

open Length39.Three Length39.Four.Chart
variable {f : V K}

def pull (T : H →ₗ[K] End K (V K)) (J : P3 K →ₗ[K] V K) : H →ₗ[K] Rect K where
  toFun h := (T h).comp J
  map_add' := by intro a b;rw [map_add,LinearMap.add_comp]
  map_smul' := by intro t a;rw [map_smul,LinearMap.smul_comp];rfl

structure Typical (T : H →ₗ[K] End K (V K)) (f : V K) [CharZero K] : Prop where
  free : FreeOver (coefficients T) f
  top : Highest T f

theorem typical_live [CharZero K] [Uncountable K] (T : H →ₗ[K] End K (V K))
    (S : Set (V K)) (op : OpenLine K S) (ne : S.Nonempty) : ∃ f ∈ S, Typical T f := by
  obtain ⟨U,ou,nu,hi⟩ := peak_live T
  obtain ⟨f,⟨hf,hg⟩,e⟩ := free_open _ (finite_coefficients T) (S ∩ U) (op.inter ou)
    (meet_open _ _ op ou ne nu)
  exact ⟨f,hf,e,hi _ hg⟩

namespace Physical
variable [CharZero K] [IsAlgClosed K] (P : Physical T)
include P

theorem no_relation (gen : Typical T f)
    (rank : ∀ i, i ≠ 0 → 2 ≤ finrank K (T i).range)
    (J : P3 K →ₗ[K] V K) (inj : Function.Injective J) (eq : J.range = coordinateHyperplane f)
    (F : P3 K →ₗ[K] H) (rel : Reciprocal (pull T J) F) : F = 0 := by
  by_cases iso : Function.Injective F
  · have onto := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (show finrank K (P3 K) = finrank K H by rw [P.dim];simp [P3])).mp iso
    let E := LinearEquiv.ofBijective F ⟨iso,onto⟩
    let W := J.comp E.symm.toLinearMap
    exfalso
    apply P.no_inverse gen.top W _ (inj.comp E.symm.injective)
      (fun h => eq.le ⟨E.symm h,rfl⟩)
    intro i j
    obtain ⟨x,rfl⟩ := E.surjective i
    obtain ⟨y,rfl⟩ := E.surjective j
    change T (E x) (J (E.symm (E y))) = T (E y) (J (E.symm (E x)))
    rw [E.symm_apply_apply,E.symm_apply_apply]
    exact rel _ _
  by_contra bad
  obtain ⟨x,hx⟩ := DFunLike.ne_iff.mp bad
  have xn : F x ≠ 0 := hx
  obtain ⟨y,hy,yn⟩ := (Submodule.ne_bot_iff _).mp (mt LinearMap.ker_eq_bot.mp iso)
  have le : F.range ≤ (T.flip (J y)).ker := by
    rintro _ ⟨u,rfl⟩
    change T (F u) (J y) = 0
    have h : T (F u) (J y) = T (F y) (J u) := rel _ _
    rw [h,LinearMap.mem_ker.mp hy,map_zero,LinearMap.zero_apply]
  have low := (Submodule.finrank_mono le).trans (P.low _ (fun e => yn (inj (e.trans (map_zero _).symm))))
  have sub : (restrict f (T (F x))).range ≤ F.range.map (T.flip (J x)) := by
    rintro _ ⟨u,rfl⟩
    obtain ⟨w,hw⟩ := eq.ge u.property
    refine ⟨F w,⟨_,rfl⟩,?_⟩
    change T (F w) (J x) = T (F x) u.val
    rw [← hw]
    exact rel _ _
  exact (by decide : ¬(2:ℕ) ≤ 1) ((P.preserve_two gen.free (rank _ xn)).trans
    ((Submodule.finrank_mono sub).trans ((Submodule.finrank_map_le _ _).trans low)))

theorem three_sym (gen : Typical T f)
    (rank : ∀ i, i ≠ 0 → 2 ≤ finrank K (T i).range)
    (J : P3 K →ₗ[K] V K) (inj : Function.Injective J) (eq : J.range = coordinateHyperplane f) :
    finrank K (symmSpace (pull T J)) ≤ 3 := by
  let R := pull T J
  have zero : (alt R).ker = ⊥ := eq_bot_iff.mpr
    (fun _ h => P.no_relation gen rank J inj eq _ (valid _ h))
  have bound := Submodule.finrank_mono (orthogonal (T:=R))
  rw [← LinearMap.range_domRestrict,LinearMap.finrank_range_of_inj
    (fun _ _ e => Subtype.ext (readDual_inj e))] at bound
  have cost := (alt R).finrank_range_add_finrank_ker
  have price := Subspace.finrank_add_finrank_dualAnnihilator_eq (alt R).range
  rw [zero,finrank_bot,Module.finrank_linearMap,P.dim,show finrank K (P3 K) = 3 by simp [P3]] at cost
  rw [show finrank K (W K) = 12 by simp [W,V]] at price
  change finrank K (symmSpace R) ≤ 3
  omega

end Physical

end
end Length39.Four.Relations
