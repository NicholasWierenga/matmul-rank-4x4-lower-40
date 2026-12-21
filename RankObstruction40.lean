module

public import ColumnsThree40
public import SmallGap40

@[expose] public section

/-! A three-dimensional space of symmetrizers of a system on three
variables forces either a row of rank at most two or a fixed image.
The proof uses the singular symmetrizer given by the rank drop theorem. -/
namespace Length39.Three
open Matrix Module MMRank Projection44 Rank38 Square39 Moving39 Rank344 Five39 High39
noncomputable section
variable {K X H E : Type*} [Field K]
variable [AddCommGroup X] [Module K X] [FiniteDimensional K X]
variable [AddCommGroup H] [Module K H] [FiniteDimensional K H]
variable [AddCommGroup E] [Module K E]
variable {B : X →ₗ[K] E →ₗ[K] V K} {T : H →ₗ[K] X →ₗ[K] V K}

theorem slice_three (high : 3 ≤ finrank K H) :
    ∃ D : Submodule K H, finrank K D = 3 := by
  let ι := Fin.castLEEmb high
  let u := (Module.finBasis K H) ∘ ι
  have ind : LinearIndependent K u := (Module.finBasis K H).linearIndependent.comp ι ι.injective
  exact ⟨_,(finrank_span_eq_card ind).trans (Fintype.card_fin _)⟩

theorem nontrivial_singular [IsAlgClosed K] (dx : finrank K X = 3)
    (high : 3 ≤ finrank K H) (T : H →ₗ[K] X →ₗ[K] V K) :
    ∃ g : H, g ≠ 0 ∧ ∃ u : X, u ≠ 0 ∧ T g u = 0 := by
  obtain ⟨D,d⟩ := slice_three high
  obtain ⟨g,gn,u,un,eq⟩ := rank_drop d dx (by simp [V]) (T.comp D.subtype)
  exact ⟨g,fun e => gn (Subtype.ext e),u,un,eq⟩

def Symmetrizes (B : X →ₗ[K] E →ₗ[K] V K) (T : H →ₗ[K] X →ₗ[K] V K) : Prop :=
  ∀ (g : H) (C : E) (u v : X), B u C ⬝ᵥ T g v = B v C ⬝ᵥ T g u

def missingRows (B : X →ₗ[K] E →ₗ[K] V K) (v : X) :=
  coordinateOrthogonal (B v).range

omit [FiniteDimensional K X] [FiniteDimensional K H] in
theorem singular_range (pair : Symmetrizes B T) {v : X} {g : H}
    (eq : T g v = 0) : (T g).range ≤ missingRows B v := by
  rintro _ ⟨x,rfl⟩ _ ⟨C,rfl⟩
  change B v C ⬝ᵥ T g x = 0
  rw [pair,eq,dotProduct_zero]

omit [FiniteDimensional K X] in
theorem missing_rows_cap (big : ∀ v, v ≠ 0 → 3 ≤ finrank K (B v).range)
    (v : X) (vn : v ≠ 0) : finrank K (missingRows B v) ≤ 1 := by
  have := big v vn
  unfold missingRows
  rw [finrank_coordinateOrthogonal,Fintype.card_fin]
  exact (show ∀ k : ℕ, 3 ≤ k → 4-k ≤ 1 by omega) _ this

omit [FiniteDimensional K H] in
theorem hits_singular (dx : finrank K X = 3)
    (big : ∀ v, v ≠ 0 → 3 ≤ finrank K (B v).range)
    (pair : Symmetrizes B T) {g : H} (dg : finrank K (T g).range = 1)
    {x : X} {h : H} (xn : x ≠ 0) (hit : T h x ∈ (T g).range) :
    (T h).range ≤ (T g).range := by
  let S := (T g).range
  let R := (T h).domRestrict (T g).ker
  have small : R.range ≤ missingRows B x := by
    rintro _ ⟨u,rfl⟩ _ ⟨C,rfl⟩
    change B x C ⬝ᵥ T h u.val = 0
    rw [pair]
    exact singular_range pair (LinearMap.mem_ker.mp u.property) hit _ ⟨C,rfl⟩
  have low := (Submodule.finrank_mono small).trans (missing_rows_cap big x xn)
  have high := R.finrank_range_add_finrank_ker
  have d := (T g).finrank_range_add_finrank_ker
  obtain ⟨v,hv,vn⟩ := R.ker.ne_bot_iff.mp (Submodule.one_le_finrank_iff.mp (by omega))
  have vne : v.val ≠ 0 := fun e => vn (Subtype.ext e)
  have out : S = missingRows B v.val := Submodule.eq_of_le_of_finrank_le
    (singular_range pair (LinearMap.mem_ker.mp v.property))
    ((missing_rows_cap big _ vne).trans dg.ge)
  change _ ≤ S
  rw [out]
  exact singular_range pair (LinearMap.mem_ker.mp hv)

theorem fixed_when_high [IsAlgClosed K] (dx : finrank K X = 3)
    (high : 3 ≤ finrank K H) (inj : Function.Injective T)
    (big : ∀ v, v ≠ 0 → 3 ≤ finrank K (B v).range)
    (pair : Symmetrizes B T) :
    ∃ y : V K, y ≠ 0 ∧ ∀ v, y ∈ missingRows B v := by
  obtain ⟨g,gn,u,un,hu⟩ := nontrivial_singular dx high T
  have nz : (T g).range ≠ ⊥ := fun h => gn (inj ((LinearMap.range_eq_bot.mp h).trans
    (map_zero _).symm))
  let S := (T g).range
  have dg : finrank K S = 1 := le_antisymm
    ((Submodule.finrank_mono (singular_range pair hu)).trans (missing_rows_cap big u un))
    (Submodule.one_le_finrank_iff.mpr nz)
  let Q : H →ₗ[K] X →ₗ[K] ((V K) ⧸ S) := (LinearMap.compRight K S.mkQ).comp T
  have nr (x : X) (h : H) (xn : x ≠ 0) (zero : Q h x = 0) : h ∈ Q.ker := by
    have eq : T h x ∈ S := (Submodule.Quotient.mk_eq_zero S).mp zero
    have sub := hits_singular dx big pair dg xn eq
    apply LinearMap.mem_ker.mpr
    exact LinearMap.ext fun v => (Submodule.Quotient.mk_eq_zero S).mpr (sub ⟨v,rfl⟩)
  have small : finrank K Q.range ≤ 1 := by
    let _ : Nontrivial X := Module.nontrivial_of_finrank_pos (R:=K) (show 0 < finrank K X by omega)
    let _ : AddCommGroup Q.range := Submodule.addCommGroup (R:=K) _
    have d : finrank K X = finrank K ((V K) ⧸ S) := by
      rw [Submodule.finrank_quotient,dg,dx,show finrank K (V K) = 4 by simp [V]]
    apply finrank_right_le_one_of_nonsingular_bilinear (U:=Q.range) d Q.range.subtype.flip
    rintro x ⟨_,h,rfl⟩ zero
    by_cases xn : x = 0
    · exact Or.inl xn
    exact Or.inr (Subtype.ext (LinearMap.mem_ker.mp (nr _ _ xn zero)))
  obtain ⟨y,hy,yn⟩ := (T g).range.ne_bot_iff.mp nz
  refine ⟨y,yn,fun v => ?_⟩
  let L := (T.flip v).domRestrict Q.ker
  have low : L.range ≤ S := by
    rintro _ ⟨h,rfl⟩
    exact (Submodule.Quotient.mk_eq_zero S).mp
      (DFunLike.congr_fun (LinearMap.mem_ker.mp h.property) v)
  have bound := (Submodule.finrank_mono low).trans dg.le
  have ker := L.finrank_range_add_finrank_ker
  have cost := Q.finrank_range_add_finrank_ker
  obtain ⟨h,hh,hn⟩ := L.ker.ne_bot_iff.mp (Submodule.one_le_finrank_iff.mp (by omega))
  have sub : (T h.val).range ≤ S := by
    rintro _ ⟨w,rfl⟩
    exact (Submodule.Quotient.mk_eq_zero S).mp
      (DFunLike.congr_fun (LinearMap.mem_ker.mp h.property) w)
  have non : (T h.val).range ≠ ⊥ := fun e => hn (Subtype.ext
    (inj ((LinearMap.range_eq_bot.mp e).trans (map_zero _).symm)))
  have equal := Submodule.eq_of_le_of_finrank_le sub
    (dg.le.trans (Submodule.one_le_finrank_iff.mpr non))
  exact singular_range pair (show T h.val v = 0 from LinearMap.mem_ker.mp hh)
    (equal.ge hy)
end
end Length39.Three
#print axioms Length39.Three.fixed_when_high
