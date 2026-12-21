module

public import GrowthFour

@[expose] public section

/-! An open set inside a three-space with all centers scaled by
a fixed transverse row. -/
namespace High39
open Module MMRank Matrix Projection44 Moving39
noncomputable section
variable {K X Y : Type*} [Field K] [AddCommGroup X] [Module K X] [FiniteDimensional K X]
  [AddCommGroup Y] [Module K Y]
variable (Q : X →ₗ[K] V K →ₗ[K] Y) (v : V K)

structure BroadSlice (S : Set (V K)) (n d : ℕ) : Prop where
  open' : ∀ f ∈ S, ∀ g ∈ S, Set.Finite {t : K | f+t • g ∉ S}
  wide : coversThree S
  good : ∀ f ∈ S, f ⬝ᵥ v ≠ 0
  dim : ∀ f ∈ S, finrank K (fibre Q f) = n
  core : finrank K Q.ker = d
  enough : 12 + 2*d ≤ 3*n + 2
  positive : d < n
  source : finrank K X = 12
  target : ∀ T : Submodule K Y, (∀ u, (Q.flip u).range ≤ T) → 12+2*d = 3*n+2 → n-d+2 ≤ finrank K T

variable {Q v} {S : Set (V K)}
namespace BroadSlice
variable {n d : ℕ} (A : BroadSlice Q v S n d)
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
  let M := {x : V K | finrank K (T x).ker ≤ n-1}
  have op : OpenLine K M := kernel_open T (n-1)
  obtain ⟨c,hc⟩ := (((A.open' f hf g hg).union (op f (show finrank K (T f).ker ≤ n-1 by unfold T;omega) g)).insert 0).exists_notMem
  have cn : c ≠ 0 := fun h => hc (Or.inl h)
  have good : f+c • g ∈ S := by_contra (fun h => hc (Or.inr (Or.inl h)))
  have inM : f+c • g ∈ M := by_contra (fun h => hc (Or.inr (Or.inr h)))
  have hi := restricted_ker Q v L _ (A.good _ good)
  rw [inf_eq_left.mpr (sub c cn good)] at hi
  have dim := A.dim _ good
  rw [← hi,Submodule.finrank_map_subtype_eq] at dim
  have z : n ≤ n-1 := dim.ge.trans inM
  have := A.positive
  omega

theorem values_dim (f : V K) (hf : f ∈ S) : finrank K (values Q v f) = n-d := by
  have h := fibre_size Q f v (A.good _ hf)
  rw [A.dim _ hf,A.core] at h
  unfold values
  omega

theorem different (f : V K) (hf : f ∈ S) (g : V K) (hg : g ∈ S)
    (ne : values Q v f ≠ values Q v g) : g ∉ Submodule.span K {f} := by
  intro h
  obtain ⟨c,rfl⟩ := Submodule.mem_span_singleton.mp h
  apply ne
  apply Submodule.eq_of_le_of_finrank_le _ (by rw [A.values_dim _ hf,A.values_dim _ hg])
  apply Submodule.map_mono
  intro x hx u hu
  have cn : c ≠ 0 := fun h => (A.good _ hg) (by rw [h,zero_smul,zero_dotProduct])
  rw [smul_dotProduct,smul_eq_mul] at hu
  exact hx _ ((mul_eq_zero.mp hu).resolve_left cn)

theorem pair_extra [Infinite K] (f : V K) (hf : f ∈ S) (g : V K) (hg : g ∈ S)
    (ne : values Q v f ≠ values Q v g) (u : V K) (fu : f ⬝ᵥ u = 0) (gu : g ⬝ᵥ u = 0) :
    2*n+1 ≤ finrank K ↥(generated Q S ⊓ (Q.flip u).ker : Submodule K X) + d := by
  let H := generated Q S ⊓ (Q.flip u).ker
  let W := fibre Q f ⊔ fibre Q g
  have gn := A.different _ hf _ hg ne
  have fn := A.different _ hg _ hf ne.symm
  have pair := pair_size Q S n A.dim f hf g hg gn
  rw [A.core] at pair
  have cover : W ≤ H := le_inf (sup_le (fibre_in _ f hf) (fibre_in _ g hg))
    (pair_in Q f g u fu gu)
  obtain ⟨c,hc⟩ := ((A.open' _ hf _ hg).insert 0).exists_notMem
  let h := f+c • g
  have cn : c ≠ 0 := fun e => hc (Or.inl e)
  have hs : h ∈ S := by_contra (fun e => hc (Or.inr e))
  have hu : h ⬝ᵥ u = 0 := by unfold h;rw [add_dotProduct,smul_dotProduct,fu,gu,smul_zero,add_zero]
  have ha : fibre Q h ≤ H := le_inf (fibre_in _ _ hs) (fun _ hx => hx u hu)
  have ng : h ∉ Submodule.span K {g} := fun e => fn
    ((Submodule.add_mem_iff_left _ (Submodule.smul_mem _ c (Submodule.subset_span (Set.mem_singleton g)))).mp e)
  have nf : h ∉ Submodule.span K {f} := fun e => gn
    ((Submodule.smul_mem_iff _ cn).mp ((Submodule.add_mem_iff_right _
      (Submodule.subset_span (Set.mem_singleton f))).mp e))
  have lt : W < H := by
    apply lt_of_le_not_ge cover
    intro back
    have h1 := included_line Q v f g h (A.good _ hf) ng (ha.trans back)
    have h2 := included_line Q v g f h (A.good _ hg) nf
      ((ha.trans back).trans (sup_comm _ _).le)
    exact ne ((Submodule.eq_of_le_of_finrank_le h1
      (by rw [A.values_dim _ hf,A.values_dim _ hs])).symm.trans
      (Submodule.eq_of_le_of_finrank_le h2 (by rw [A.values_dim _ hg,A.values_dim _ hs])))
  have hh := Submodule.finrank_lt_finrank_of_lt lt
  change finrank K W + d = n+n at pair
  change 2*n+1 ≤ finrank K H + d
  omega

variable [Infinite K]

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
    · apply A.specialize f hf h hh
      intro t tn ht
      apply good _ ht
      rw [add_dotProduct,smul_dotProduct,fn,zero_add]
      exact smul_ne_zero tn hu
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

theorem constant (f : V K) (hf : f ∈ S) (g : V K) (hg : g ∈ S) :
    values Q v f = values Q v g := by
  classical
  by_contra ne
  have lo : finrank K (Submodule.span K {f,g}) ≤ 2 := by
    have hi := finrank_span_le_card (R:=K) ({f,g} : Set (V K))
    rw [Set.toFinset_card,Set.fintypeCard_eq_ncard] at hi
    have e := hi.trans (Set.ncard_insert_le f {g})
    rw [Set.ncard_singleton] at e
    exact e
  obtain ⟨h,hh,hn⟩ := A.wide _ lo
  obtain ⟨u,hu,out⟩ := separate_row _ h hn
  have lower := A.pair_extra f hf g hg ne u (out _ (Submodule.subset_span (by simp)))
    (out _ (Submodule.subset_span (by simp)))
  let H := generated Q S
  let T := (Q.flip u).domRestrict H
  let W := H.map (Q.flip u)
  have high : n-d+1 ≤ finrank K W := by
    by_contra! low
    have le : finrank K W ≤ n-d := by omega
    have e := Submodule.eq_of_le_of_finrank_le (A.simultaneous u h hh hu f hf)
      (le.trans_eq (A.values_dim _ hf).symm)
    have d := Submodule.eq_of_le_of_finrank_le (A.simultaneous u h hh hu g hg)
      (le.trans_eq (A.values_dim _ hg).symm)
    exact ne (e.trans d.symm)
  have eq : T.ker.map H.subtype = H ⊓ (Q.flip u).ker := by
    ext x
    constructor
    · rintro ⟨z,hz,rfl⟩
      exact ⟨z.property,hz⟩
    · rintro ⟨hx,hk⟩
      exact ⟨⟨x,hx⟩,hk,rfl⟩
  have kt : 2*n+1 ≤ finrank K T.ker + d := by
    rw [← Submodule.finrank_map_subtype_eq H T.ker,eq]
    exact lower
  have sum : finrank K W + finrank K T.ker = finrank K H := by
    unfold W
    rw [← LinearMap.range_domRestrict]
    exact T.finrank_range_add_finrank_ker
  have enough := A.enough
  have highH := H.finrank_le
  rw [A.source] at highH
  have top : H = ⊤ := Submodule.eq_top_of_finrank_eq (by rw [A.source];omega)
  have req : n-d+2 ≤ finrank K W := by
    refine A.target W ?_ (by omega)
    intro w
    rintro _ ⟨x,rfl⟩
    exact A.all_in u h hh hu w (show x ∈ H by rw [top];trivial)
  omega

end BroadSlice
end
end High39
