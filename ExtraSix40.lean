module

public import ExtraLine40

@[expose] public section

/-! Through any line with three values, each plane contributes
at most one further value. Two complementary lines suffice. -/
namespace Length39.ExtraBand
open Module MMRank Matrix Projection44 Moving39 High39 High39.Band
noncomputable section
variable {K X Y : Type*} [Field K] [AddCommGroup X] [Module K X] [FiniteDimensional K X]
  [AddCommGroup Y] [Module K Y] [FiniteDimensional K Y]
variable {Q : X →ₗ[K] V K →ₗ[K] Y} {v : V K} {S T : Set (V K)}

variable [Infinite K] (A : Band Q v S)
include A

variable (op : OpenLine K S) (ne : S.Nonempty)
    (cap : finrank K (generated Q S) ≤ 13 + finrank K (valueSpan Q v S))
    (large : 5 ≤ finrank K (valueSpan Q v S))

include op

omit [Infinite K] in
theorem outside_finite {g : V K} (hg : g ∈ S) {W : Submodule K Y}
    (out : ¬values Q v g ≤ W) (p : V K) :
    {c : K | g + c • p ∉ S ∨ values Q v (g + c • p) ≤ W}.Finite := by
  let L := W.comap (Q.flip v)
  have h : ¬ fibre Q g ≤ L := fun e => out (Submodule.map_le_iff_le_comap.mpr e)
  have strict : fibre Q g ⊓ L < fibre Q g := lt_of_le_not_ge inf_le_left
    (fun e => h (e.trans inf_le_right))
  have low := Submodule.finrank_lt_finrank_of_lt strict
  rw [A.dim g hg,← restricted_ker Q v L g (A.good g hg),Submodule.finrank_map_subtype_eq] at low
  let T := restrictedWedge Q v L
  let M := {x : V K | finrank K (T x).ker ≤ 5}
  have ok : OpenLine K M := kernel_open T 5
  refine ((op g hg p).union (ok g (show finrank K (T g).ker ≤ 5 by unfold T;omega) p)).subset ?_
  intro c hc
  by_cases good : g+c • p ∈ S
  · right
    intro hi
    have e := restricted_ker Q v L _ (A.good _ good)
    have sub : fibre Q (g+c • p) ≤ L := Submodule.map_le_iff_le_comap.mp
      ((show g+c • p ∉ S ∨ values Q v (g+c • p) ≤ W from hc).resolve_left (not_not.mpr good))
    rw [inf_eq_left.mpr sub] at e
    have dim := A.dim _ good
    rw [← e,Submodule.finrank_map_subtype_eq] at dim
    exact (by decide : ¬6 ≤ (5:ℕ)) (dim.ge.trans hi)
  exact Or.inl good

include ne cap large

theorem six : finrank K (valueSpan Q v S) ≤ 6 := by
  obtain ⟨P,dp,high⟩ := high_line A op ne cap large
  let W := valueSpan Q v (S ∩ (P : Set (V K)))
  have dw : finrank K W = 3 := high
  obtain ⟨g,hg,out⟩ := strict_value (Q:=Q) (v:=v) (S:=S) W (by omega)
  have go : g ∉ P := fun e => out (in_values ⟨hg,e⟩)
  let R := P ⊔ Submodule.span K {g}
  have dr : finrank K R = finrank K P + 1 := Submodule.finrank_sup_span_singleton go
  have gr : g ∈ R := Submodule.mem_sup_right (Submodule.mem_span_singleton_self _)
  have dr3 : finrank K R = 3 := by
    have inside : W ⊔ values Q v g ≤ valueSpan Q v (S ∩ (R : Set (V K))) := sup_le
      (values_mono (fun f hf => ⟨hf.1,(show P ≤ R from le_sup_left) hf.2⟩)) (in_values ⟨hg,gr⟩)
    have strict : W < W ⊔ values Q v g :=
      lt_of_le_not_ge le_sup_left (fun back => out (le_sup_right.trans back))
    by_contra h
    have low := Submodule.finrank_lt_finrank_of_lt strict
    have hi := (Submodule.finrank_mono inside).trans (three_line A op ne cap large R (by omega))
    omega
  obtain ⟨w,hw,wo⟩ := escape op ne dr3.le
  let T := Submodule.span K {g} ⊔ Submodule.span K {w}
  have gt : g ∈ T := Submodule.mem_sup_left (Submodule.mem_span_singleton_self _)
  have dt : finrank K T ≤ 2 := by
    have gn : g ≠ 0 := fun e => go (by rw [e];exact Submodule.zero_mem _)
    have free : w ∉ Submodule.span K {g} := fun e => wo ((show Submodule.span K {g} ≤ R from le_sup_right) e)
    unfold T
    rw [Submodule.finrank_sup_span_singleton free,finrank_span_singleton gn]
  have full : P ⊔ T = ⊤ := by
    unfold T
    rw [← sup_assoc]
    exact Submodule.eq_top_of_finrank_eq ((Submodule.finrank_sup_span_singleton wo).trans
      (by rw [dr3];simp [V]))
  let Z := valueSpan Q v (S ∩ (T : Set (V K)))
  have sub : valueSpan Q v S ≤ W ⊔ Z := by
    apply values_le
    intro x hx
    obtain ⟨q,hq,p,hp,rfl⟩ := Submodule.mem_sup.mp (show x ∈ P ⊔ T by rw [full];trivial)
    let B := {c : K | g+c • p ∉ S ∨ values Q v (g+c • p) ≤ W}
    let D := insert (0 : K) ((fun t : K => t⁻¹) '' B)
    have fin : D.Finite := ((outside_finite A op hg out p).image (fun t : K => t⁻¹)).insert 0
    apply Submodule.map_le_iff_le_comap.mpr
    apply A.specialize_many _ hx g hg D fin
    intro t ht hgood
    have tn : t ≠ 0 := fun e => ht (Or.inl e)
    let u := g+t⁻¹ • p
    have clean : t⁻¹ ∉ B := fun h => ht (Or.inr ⟨t⁻¹,h,inv_inv t⟩)
    have hu : u ∈ S := by_contra (fun h => clean (Or.inl h))
    have outside : ¬ values Q v u ≤ W := fun h => clean (Or.inr h)
    have hit : q+p+t • g ∈ P ⊔ Submodule.span K {u} := by
      refine Submodule.mem_sup.mpr ⟨q,hq,t • u,Submodule.mem_span_singleton.mpr ⟨t,rfl⟩,?_⟩
      unfold u
      rw [smul_add,smul_inv_smul₀ tn]
      abel
    have ut : values Q v u ≤ Z := in_values ⟨hu,T.add_mem gt (T.smul_mem _ hp)⟩
    have proj := through_line A op ne cap large P dp high hu outside
    exact Submodule.map_le_iff_le_comap.mp
      ((in_values (Q:=Q) (v:=v) (show q+p+t • g ∈ S ∩
        ((P ⊔ Submodule.span K {u} : Submodule K (V K)) : Set (V K)) from ⟨hgood,hit⟩)).trans
        (proj.trans (sup_le le_sup_left (ut.trans le_sup_right))))
  have lo := Submodule.finrank_mono sub
  have eq := Submodule.finrank_sup_add_finrank_inf_eq W Z
  have dz : finrank K Z ≤ 3 := three_line A op ne cap large T dt
  omega

end
end Length39.ExtraBand
#print axioms Length39.ExtraBand.six
