module

public import NarrowThree40

@[expose] public section

/-! A simple member forces a rank-two evaluation. The symmetrizer rows at that argument have one common direction. -/
namespace Length39.Four.Relations
open Module Matrix MMRank Projection44 Rank38 Square39 Moving39 Rank344 Five39 High39
open High39.Last
noncomputable section
variable {K : Type*} [Field K]


open Length39.Four.Chart
variable {H : Type*} [AddCommGroup H] [Module K H] [FiniteDimensional K H]
variable {T : H →ₗ[K] Rect K} {b : V K}
variable {D : Type*} [AddCommGroup D] [Module K D] [FiniteDimensional K D]
variable {G : Submodule K (Rect K)}
variable {B : D →ₗ[K] P3 K →ₗ[K] Rect K}
variable {d e : D} {r s : P3 K}

def Spanning (T : H →ₗ[K] Rect K) : Prop :=
  ∀ b : V K, b ≠ 0 → ∃ h u, b ⬝ᵥ T h u ≠ 0

structure Axis (T : H →ₗ[K] Rect K) (r : P3 K) (b : V K) : Prop where
  rn : r ≠ 0
  bn : b ≠ 0
  one : ∀ C ∈ symmSpace T, C r ∈ Submodule.span K {b}
  price : finrank K (T.flip r).range = 2

omit [FiniteDimensional K H] in
theorem spanAlong (all : Spanning T) (bn : b ≠ 0)
    (L : Submodule K (Rect K)) (inc : L ≤ symmSpace T)
    (line : ∀ C ∈ L, ∀ u, C u ∈ Submodule.span K {b}) : finrank K L ≤ 1 := by
  obtain ⟨h,x,nz⟩ := all _ bn
  let A := (eval x).domRestrict L
  have inj : Function.Injective A := by
    apply (injective_iff_map_eq_zero _).mpr
    intro C e
    have zero : C.val x = 0 := e
    apply Subtype.ext
    apply LinearMap.ext
    intro u
    obtain ⟨c,hc⟩ := Submodule.mem_span_singleton.mp (line _ C.property u)
    have eq := inc C.property h u x
    rw [← hc,smul_dotProduct,zero,zero_dotProduct,smul_eq_mul] at eq
    rw [← hc,(mul_eq_zero.mp eq).resolve_right nz,zero_smul];rfl
  have sub : A.range ≤ Submodule.span K {b} := by
    rintro _ ⟨C,rfl⟩
    exact line _ C.property x
  rw [← LinearMap.finrank_range_of_inj inj]
  exact (Submodule.finrank_mono sub).trans_eq (finrank_span_singleton bn)

omit [FiniteDimensional K H] [FiniteDimensional K D] in
theorem axis_price (all : Spanning T) (high : 2 ≤ finrank K (T.flip r).range)
    (inj : Function.Injective (B d)) (sys : Signal (symmSpace T) B)
    (nr : finrank K (B d r).range = 1) :
    finrank K (T.flip r).range = 2 := by
  let K₀ := (B d r).ker
  let L := K₀.map (B d)
  have two : finrank K L = 2 := by
    unfold L
    rw [← LinearMap.range_domRestrict,LinearMap.finrank_range_of_inj (fun _ _ h => Subtype.ext (inj h))]
    have h := (B d r).finrank_range_add_finrank_ker
    rw [nr,show finrank K (P3 K) = 3 by simp [P3]] at h
    unfold K₀
    omega
  have sub : L ≤ symmSpace T := by
    rintro _ ⟨v,_,rfl⟩
    exact sys.inside d ⟨v,rfl⟩
  let Y := coordinateOrthogonal (T.flip r).range
  have line (C : Rect K) (hC : C ∈ L) (u : P3 K) : C u ∈ Y := by
    obtain ⟨v,hv,rfl⟩ := hC
    intro _ hh
    obtain ⟨h,rfl⟩ := hh
    have zero : B d v r = 0 := (sys.sym d v r).trans (LinearMap.mem_ker.mp hv)
    change T h r ⬝ᵥ B d v u = 0
    have mem : B d v ∈ symmSpace T := sys.inside d ⟨v,rfl⟩
    rw [dotProduct_comm,mem h u r,zero,zero_dotProduct]
  have dim : 2 ≤ finrank K Y := by
    by_contra! low
    obtain ⟨C,hC,cn⟩ := (Submodule.ne_bot_iff _).mp
      (Submodule.one_le_finrank_iff.mp ((by decide : 1 ≤ 2).trans two.ge))
    obtain ⟨u,hu⟩ := DFunLike.ne_iff.mp cn
    have un : C u ≠ 0 := hu
    have eq := Submodule.eq_of_le_of_finrank_le
      ((Submodule.span_singleton_le_iff_mem _ _).mpr (line C hC u))
      ((Nat.le_of_lt_succ low).trans_eq (finrank_span_singleton un).symm)
    exact (by decide : ¬ (2:ℕ) ≤ 1) (two.ge.trans
      (spanAlong all un L sub (fun _ h _ => eq.ge (line _ h _))))
  unfold Y at dim
  rw [finrank_coordinateOrthogonal,Fintype.card_fin] at dim
  exact (show ∀ m : ℕ, 2 ≤ 4-m → 2 ≤ m → m=2 by omega) _ dim high

omit [FiniteDimensional K H] [FiniteDimensional K D] in
theorem simple_axis [CharZero K] [IsAlgClosed K] (all : Spanning T)
    (high : ∀ u, u ≠ 0 → 2 ≤ finrank K (T.flip u).range)
    (sys : Signal (symmSpace T) B) {C : Rect K} (mem : C ∈ symmSpace T)
    (cn : C ≠ 0) (rank : finrank K C.range = 1) (eq : C.range = Submodule.span K {b}) :
    ∃ r, Axis T r b := by
  obtain ⟨d,inj⟩ := sys.invertible
  obtain ⟨r,hr⟩ := (sys.full inj).ge mem
  have rn : r ≠ 0 := fun e => cn (hr.symm.trans (by rw [e,map_zero]))
  have bn : b ≠ 0 := by
    intro e
    rw [eq,e,Submodule.span_zero_singleton,finrank_bot] at rank
    contradiction
  refine ⟨r,rn,bn,?_,axis_price all (high r rn) inj sys (by rw [hr,rank])⟩
  intro A hA
  obtain ⟨x,rfl⟩ := (sys.full inj).ge hA
  rw [sys.sym,hr,← eq]
  exact ⟨x,rfl⟩

end
end Length39.Four.Relations
