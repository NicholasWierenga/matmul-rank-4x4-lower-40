module

public import NoHighPoint40

@[expose] public section

/-! Five independent symmetric families force evaluation rank exactly two. -/
namespace Length39.Four.Chart
open Matrix Module MMRank Projection44 Rank38 Square39 Moving39 Rank344 Five39 High39 High39.Last
noncomputable section
variable {K H : Type*} [Field K] [AddCommGroup H] [Module K H] [FiniteDimensional K H]
variable {T : H →ₗ[K] P3 K →ₗ[K] V K}


variable {D : Type*} [AddCommGroup D] [Module K D] [FiniteDimensional K D]
variable {B : D →ₗ[K] P3 K →ₗ[K] Rect K}

structure Families (T : H →ₗ[K] P3 K →ₗ[K] V K)
    (B : D →ₗ[K] P3 K →ₗ[K] Rect K) : Prop where
  cap : finrank K (symmSpace T) ≤ 4
  five : 5 ≤ finrank K D
  symmetry : ∀ d u v, B d u v = B d v u
  pair : ∀ d u, B d u ∈ symmSpace T
  faithful : Function.Injective B
  width : ∀ u, u ≠ 0 → 2 ≤ finrank K (R T u)

namespace Families
variable (A : Families T B)
include A

omit [FiniteDimensional K H] in
theorem rich : Rich T := by
  refine ⟨A.cap,A.width,?_⟩
  intro u high
  have low : finrank K (B.flip u).range ≤ 4 :=
    (Submodule.finrank_mono (show (B.flip u).range ≤ symmSpace T by
      rintro _ ⟨d,rfl⟩;exact A.pair d u)).trans A.cap
  have ne : (B.flip u).ker ≠ ⊥ := Submodule.one_le_finrank_iff.mp
    ((show ∀ i j k : ℕ, i ≤ 4 → i+j=k → 5 ≤ k → 1 ≤ j by omega) _ _ _
      low (B.flip u).finrank_range_add_finrank_ker A.five)
  obtain ⟨d,h,n⟩ := (Submodule.ne_bot_iff _).mp ne
  obtain ⟨v,hv⟩ := DFunLike.ne_iff.mp (show B d ≠ 0 from
    fun e => n (A.faithful (e.trans (map_zero _).symm)))
  have vn : B d v ≠ 0 := hv
  have sub (w) : B d w ∈ Z T u := by
    refine ⟨A.pair _ _,?_⟩
    change B d w u = 0
    rw [A.symmetry,show B d u = 0 from h,LinearMap.zero_apply]
  have tiny : finrank K (Z T u) ≤ 1 :=
    (show ∀ i j k : ℕ, 3 ≤ i → i+j=k → k ≤ 4 → j ≤ 1 by omega) _ _ _
      (show 3 ≤ finrank K (R T u) from high) (count_kernel (eval u) (symmSpace T)) A.cap
  refine ⟨_,sub v,vn,?_⟩
  have le : (B d v).range ≤ (Z T u).map (eval v) := by
    rintro _ ⟨w,rfl⟩
    exact ⟨_,sub w,A.symmetry _ _ _⟩
  exact (Submodule.finrank_mono le).trans ((Submodule.finrank_map_le _ _).trans tiny)

omit [FiniteDimensional K H] in
theorem two [Infinite K] (u : P3 K) (un : u ≠ 0) : finrank K (R T u) = 2 :=
  le_antisymm (Nat.le_of_lt_succ (lt_of_not_ge (A.rich.no_high u))) (A.width _ un)

omit [FiniteDimensional K H] in
theorem fixed_impossible [Infinite K] (L : Submodule K (V K)) (small : finrank K L ≤ 2)
    (common : ∀ u, R T u ≤ L) : False := by
  have whole (u : P3 K) (un : u ≠ 0) : R T u = L :=
    Submodule.eq_of_le_of_finrank_le (common u) (small.trans_eq (A.two _ un).symm)
  have zero (h : H) (v : P3 K) (y : V K) (hy : y ∈ L) : y ⬝ᵥ T h v = 0 := by
    let X := coordinateOrthogonal L
    let F := X.mkQ.comp (T h)
    have low : finrank K ((V K) ⧸ X) ≤ 2 := by
      unfold X
      rw [Submodule.finrank_quotient,finrank_coordinateOrthogonal,Fintype.card_fin,
        show finrank K (V K) = 4 by simp [V]]
      exact (show ∀ k : ℕ, k ≤ 2 → 4-(4-k) ≤ 2 by omega) _ small
    obtain ⟨u,hu,un⟩ := (Submodule.ne_bot_iff _).mp
      (LinearMap.ker_ne_bot_of_finrank_lt (f:=F) (by rw [show finrank K (P3 K) = 3 by simp [P3]];exact Nat.lt_succ_of_le low))
    obtain ⟨C,hC,rfl⟩ := (whole u un).ge hy
    change C u ⬝ᵥ T h v = 0
    rw [hC h]
    exact (show T h u ∈ X from (Submodule.Quotient.mk_eq_zero _).mp hu) _
      (common _ ⟨C,hC,rfl⟩)
  let M : (P3 K →ₗ[K] L) →ₗ[K] Rect K := L.subtype.compRight K
  have inj : Function.Injective M := by
    intro C D e
    apply LinearMap.ext
    intro u
    exact Subtype.ext (DFunLike.congr_fun e u)
  have sub : M.range ≤ symmSpace T := by
    rintro _ ⟨C,rfl⟩ h v w
    exact (zero h w _ (C v).property).trans (zero h v _ (C w).property).symm
  have cap := (Submodule.finrank_mono sub).trans A.cap
  obtain ⟨x,xn⟩ := exists_ne (0 : P3 K)
  rw [LinearMap.finrank_range_of_inj inj,Module.finrank_linearMap,
    show finrank K (P3 K) = 3 by simp [P3],← whole x xn,A.two x xn] at cap
  contradiction

end Families

end
end Length39.Four.Chart
