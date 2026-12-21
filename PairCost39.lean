module

public import PairedTest39

@[expose] public section

/-! Two independent blocked rows would cost four further
dimensions beyond the combined readings. -/
namespace Length39.Joint
open Matrix Module MMRank Projection44 Rank38 Square39 Moving39 Rank344 Five39 High39
noncomputable section
variable {K I : Type*} [Field K] [Fintype I]
variable {a : Square K I} {η : V K} {J : Chart K} {u : P3 K}
variable {S : Set (V K)} {f g r s : V K}
variable {R : Test K} {n : ℕ}
open High39.Last High39.Tests Length39.Projected


section
variable {X : Type*} [AddCommGroup X] [Module K X] [FiniteDimensional K X]
variable (D : Submodule K (X →ₗ[K] V K)) (J : X →ₗ[K] V K)

abbrev doubleAt (u : X) (x y : V K) := (atPair u x).prod (atPair u y)

omit [Fintype I] [FiniteDimensional K X] in
theorem blocked_pair {u : X} {x y : V K}
    (jn : J u ≠ 0) (hx : Q D u x = 0) (hy : Q D u y = 0) :
    finrank K ((both D J).map (doubleAt u x y)) ≤ 2 := by
  let L := Submodule.span K {J u}
  have sub : (both D J).map (doubleAt u x y) ≤ L.prod L := by
    rintro _ ⟨F,hF,rfl⟩
    obtain ⟨_,⟨g,rfl⟩,_,⟨s,rfl⟩,rfl⟩ := Submodule.mem_sup.mp hF
    rw [map_add]
    change (unpack D g (Q D u x) + (s ⬝ᵥ x) • J u,
      unpack D g (Q D u y) + (s ⬝ᵥ y) • J u) ∈ L.prod L
    rw [hx,hy,map_zero,zero_add,zero_add]
    exact ⟨Submodule.mem_span_singleton.mpr ⟨_,rfl⟩,Submodule.mem_span_singleton.mpr ⟨_,rfl⟩⟩
  exact (Submodule.finrank_mono sub).trans ((square_cap L).trans
    (by unfold L;rw [finrank_span_singleton jn]))

omit [Fintype I] in
theorem mixed_lower (large : 5 ≤ finrank K D) (dim : finrank K X = 3)
    (inj : Function.Injective J) (u : X) (jn : J u ≠ 0) :
    23 ≤ finrank K (both D J) := by
  by_cases d : finrank K D = 5
  · exact mixed_size D J d dim.ge inj u jn
  let _ : AddCommGroup D := Submodule.addCommGroup (R:=K) (M:=X →ₗ[K] V K) _
  let _ : AddCommGroup (Space K X) := LinearMap.addCommGroup
  have low := Submodule.finrank_mono (show (pack D).range ≤ both D J from le_sup_left)
  rw [LinearMap.finrank_range_of_inj (pack_inj D),
    show finrank K (Fin 4 → D) = 4 * finrank K D by simp [Module.finrank_pi_fintype]] at low
  omega

omit [Fintype I] in
theorem pair_cost (W : Submodule K (Space K X)) (sub : both D J ≤ W)
    (large : 5 ≤ finrank K D) (dim : finrank K X = 3) (inj : Function.Injective J)
    {u : X} {x y : V K} (jn : J u ≠ 0) (hx : Q D u x = 0) (hy : Q D u y = 0)
    (high : 6 ≤ finrank K (W.map (doubleAt u x y))) : 27 ≤ finrank K W := by
  let _ : AddCommGroup (Space K X) := LinearMap.addCommGroup
  let T := doubleAt u x y
  have small := blocked_pair D J jn hx hy
  have low := mixed_lower D J large dim inj u jn
  have le := Submodule.finrank_mono (inf_le_inf_right T.ker sub)
  have e := count_kernel (K:=K) (X:=Space K X) (Z:=Pair K) T (both D J)
  have d := count_kernel (K:=K) (X:=Space K X) (Z:=Pair K) T W
  change finrank K ((both D J).map T) ≤ 2 at small
  change 6 ≤ finrank K (W.map T) at high
  exact (show ∀ a b c d e f : ℕ, a ≤ 2 → 23 ≤ c → b ≤ e → a+b=c → d+e=f → 6 ≤ d → 27 ≤ f
    by intros; omega) _ _ _ _ _ _ small low le e d high

end
end
end Length39.Joint
