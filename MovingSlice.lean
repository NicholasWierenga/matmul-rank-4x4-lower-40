module

public import FibreMotion

@[expose] public section

/-! An open set inside a three-space with all centers scaled by
a fixed transverse row. -/
namespace Moving39
open Module MMRank Matrix Projection44
noncomputable section
variable {K X Y : Type*} [Field K] [AddCommGroup X] [Module K X] [FiniteDimensional K X]
  [AddCommGroup Y] [Module K Y]
variable (Q : X →ₗ[K] V K →ₗ[K] Y) (v : V K)

structure SliceData (S : Set (V K)) : Prop where
  open' : ∀ f ∈ S, ∀ g ∈ S, Set.Finite {t : K | f+t • g ∉ S}
  wide : coversThree S
  good : ∀ f ∈ S, f ⬝ᵥ v ≠ 0
  dim : ∀ f ∈ S, finrank K (fibre Q f) = 4
  core : finrank K Q.ker = 1
  source : finrank K X = 12
  target : ∀ T : Submodule K Y, (∀ u, (Q.flip u).range ≤ T) → 5 ≤ finrank K T

def restrictedWedge (L : Submodule K X) : V K →ₗ[K] L →ₗ[K] V K →ₗ[K] Y where
  toFun f := (wedge Q v f).domRestrict L
  map_add' := by intros;rw [map_add];rfl
  map_smul' := by intros;rw [map_smul];rfl

omit [FiniteDimensional K X] in
theorem restricted_ker (L : Submodule K X) (f : V K) (fn : f ⬝ᵥ v ≠ 0) :
    (restrictedWedge Q v L f).ker.map L.subtype = fibre Q f ⊓ L := by
  rw [← wedge_ker Q v f fn]
  ext x
  constructor
  · rintro ⟨z,hz,rfl⟩
    exact ⟨hz,z.property⟩
  · rintro ⟨hx,hl⟩
    exact ⟨⟨x,hl⟩,hx,rfl⟩

variable {Q v} {S : Set (V K)}
namespace SliceData
variable (A : SliceData Q v S)
include A

theorem specialize [Infinite K] (f : V K) (hf : f ∈ S) (g : V K) (hg : g ∈ S)
    (L : Submodule K X) (sub : ∀ t : K, t ≠ 0 → f+t • g ∈ S → fibre Q (f+t • g) ≤ L) :
    fibre Q f ≤ L := by
  by_contra h
  have strict : fibre Q f ⊓ L < fibre Q f := lt_of_le_not_ge inf_le_left
    (fun e => h (e.trans inf_le_right))
  have low := Submodule.finrank_lt_finrank_of_lt strict
  rw [A.dim f hf,← restricted_ker Q v L f (A.good f hf),Submodule.finrank_map_subtype_eq] at low
  let T := restrictedWedge Q v L
  let M := {x : V K | finrank K (T x).ker ≤ 3}
  have op : OpenLine K M := kernel_open T 3
  obtain ⟨c,hc⟩ := (((A.open' f hf g hg).union (op f (Nat.le_of_lt_succ low) g)).insert 0).exists_notMem
  have cn : c ≠ 0 := fun h => hc (Or.inl h)
  have good : f+c • g ∈ S := by_contra (fun h => hc (Or.inr (Or.inl h)))
  have inM : f+c • g ∈ M := by_contra (fun h => hc (Or.inr (Or.inr h)))
  have hi := restricted_ker Q v L _ (A.good _ good)
  rw [inf_eq_left.mpr (sub c cn good)] at hi
  have dim := A.dim _ good
  rw [← hi,Submodule.finrank_map_subtype_eq] at dim
  exact (by decide : ¬4 ≤ 3) (dim.ge.trans inM)

end SliceData
end
end Moving39
