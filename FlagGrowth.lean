module

public import LastPair

@[expose] public section

/-! Rank growth along flags of centers, via the fibers of the defect
operator. No parametrization of the line of values is needed. -/
namespace High39
open Module MMRank Matrix Projection44 Moving39
noncomputable section
variable {K X Y : Type*} [Field K] [AddCommGroup X] [Module K X] [FiniteDimensional K X]
  [AddCommGroup Y] [Module K Y] [FiniteDimensional K Y]
variable (Q : X →ₗ[K] V K →ₗ[K] Y) (v : V K) (S : Set (V K))

abbrev valueSpan := (generated Q S).map (Q.flip v)

structure Band : Prop where
  open' : ∀ f ∈ S, ∀ g ∈ S, Set.Finite {t : K | f+t • g ∉ S}
  good : ∀ f ∈ S, f ⬝ᵥ v ≠ 0
  dim : ∀ f ∈ S, finrank K (fibre Q f) = 6
  core : finrank K Q.ker = 5

variable {Q v S}
namespace Band
variable (A : Band Q v S)
include A

omit [FiniteDimensional K X] [FiniteDimensional K Y] in
theorem cut (P : Submodule K (V K)) : Band Q v (S ∩ (P : Set (V K))) := by
  refine ⟨?_,fun f h => A.good f h.1,fun f h => A.dim f h.1,A.core⟩
  intro f hf g hg
  exact (A.open' f hf.1 g hg.1).subset
    (fun t ht e => ht ⟨e,P.add_mem hf.2 (P.smul_mem _ hg.2)⟩)

omit [FiniteDimensional K Y] in
theorem specialize_many [Infinite K] (f : V K) (hf : f ∈ S) (g : V K) (hg : g ∈ S)
    (bad : Set K) (fin : bad.Finite)
    (L : Submodule K X) (sub : ∀ t : K, t ∉ bad → f+t • g ∈ S → fibre Q (f+t • g) ≤ L) :
    fibre Q f ≤ L := by
  by_contra h
  have strict : fibre Q f ⊓ L < fibre Q f := lt_of_le_not_ge inf_le_left
    (fun e => h (e.trans inf_le_right))
  have low := Submodule.finrank_lt_finrank_of_lt strict
  rw [A.dim f hf,← restricted_ker Q v L f (A.good f hf),Submodule.finrank_map_subtype_eq] at low
  let T := restrictedWedge Q v L
  let M := {x : V K | finrank K (T x).ker ≤ 5}
  have op : OpenLine K M := kernel_open T 5
  obtain ⟨c,hc⟩ := (fin.union ((A.open' f hf g hg).union (op f (show finrank K (T f).ker ≤ 5 by unfold T;omega) g))).exists_notMem
  have cn : c ∉ bad := fun h => hc (Or.inl h)
  have good : f+c • g ∈ S := by_contra (fun h => hc (Or.inr (Or.inl h)))
  have inM : f+c • g ∈ M := by_contra (fun h => hc (Or.inr (Or.inr h)))
  have hi := restricted_ker Q v L _ (A.good _ good)
  rw [inf_eq_left.mpr (sub c cn good)] at hi
  have dim := A.dim _ good
  rw [← hi,Submodule.finrank_map_subtype_eq] at dim
  have z : 6 ≤ 5 := dim.ge.trans inM
  omega

omit [FiniteDimensional K Y] in
theorem values_dim (f : V K) (hf : f ∈ S) : finrank K (values Q v f) = 1 := by
  have h := fibre_size Q f v (A.good _ hf)
  rw [A.dim _ hf,A.core] at h
  unfold values
  omega


variable [Infinite K]

omit [FiniteDimensional K Y] in
theorem simultaneous (u : V K) (h : V K) (hh : h ∈ S) (hu : h ⬝ᵥ u ≠ 0)
    (f : V K) (hf : f ∈ S) :
    values Q v f ≤ (generated Q S).map (Q.flip u) := by
  let L := ((generated Q S).map (Q.flip u)).comap (Q.flip v)
  have good (g : V K) (hg : g ∈ S) (gu : g ⬝ᵥ u ≠ 0) : fibre Q g ≤ L := by
    intro x hx
    change Q x v ∈ (generated Q S).map (Q.flip u)
    rw [fibre_value Q g x hx u gu v]
    exact Submodule.smul_mem _ _ ⟨x,fibre_in _ _ hg hx,rfl⟩
  have sub : fibre Q f ≤ L := by
    by_cases fn : f ⬝ᵥ u = 0
    · apply A.specialize_many f hf h hh {0} (Set.finite_singleton _)
      intro t tn ht
      apply good _ ht
      rw [add_dotProduct,smul_dotProduct,fn,zero_add]
      exact smul_ne_zero (show t ≠ 0 from tn) hu
    exact good f hf fn
  rintro _ ⟨x,hx,rfl⟩
  exact sub hx

theorem all_in (u : V K) (h : V K) (hh : h ∈ S) (hu : h ⬝ᵥ u ≠ 0)
    (w : V K) :
    generated Q S ≤ ((generated Q S).map (Q.flip u)).comap (Q.flip w) := by
  apply iSup_le
  intro f x hx
  change Q x w ∈ (generated Q S).map (Q.flip u)
  rw [fibre_value Q f.val x hx v (A.good _ f.property) w]
  exact Submodule.smul_mem _ _ (A.simultaneous u h hh hu _ f.property ⟨x,hx,rfl⟩)


theorem along (u : V K) (h : V K) (hh : h ∈ S) (hu : h ⬝ᵥ u ≠ 0) :
    valueSpan Q v S ≤ (generated Q S).map (Q.flip u) :=
  Submodule.map_le_iff_le_comap.mpr (A.all_in u h hh hu v)

theorem grow (P : Submodule K (V K)) (h : V K) (hh : h ∈ S) (out : h ∉ P) :
    finrank K (generated Q (S ∩ (P : Set (V K)))) + finrank K (valueSpan Q v S) ≤
      finrank K (generated Q S) := by
  obtain ⟨u,hu,van⟩ := separate_row P h out
  let G := generated Q S
  let L := (Q.flip u).domRestrict G
  have le : generated Q (S ∩ (P : Set (V K))) ≤ L.ker.map G.subtype := by
    apply iSup_le
    intro f x hx
    exact ⟨⟨x,fibre_in Q f.val f.property.1 hx⟩,hx u (van _ f.property.2),rfl⟩
  have hi : valueSpan Q v S ≤ L.range := by
    unfold L
    rw [LinearMap.range_domRestrict]
    exact A.along u h hh hu
  have low := Submodule.finrank_mono le
  rw [Submodule.finrank_map_subtype_eq] at low
  exact (Nat.add_le_add low (Submodule.finrank_mono hi)).trans_eq
    ((Nat.add_comm _ _).trans L.finrank_range_add_finrank_ker)

end Band
end
end High39
