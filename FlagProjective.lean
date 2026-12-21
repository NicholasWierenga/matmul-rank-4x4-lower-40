module

public import FlagCap

@[expose] public section

/-! A flag carrying independent value lines gains exactly one
value dimension at each step, by interpolation along projective lines. -/
namespace High39
open Module MMRank Matrix Projection44 Moving39
noncomputable section
variable {K X Y : Type*} [Field K] [AddCommGroup X] [Module K X] [FiniteDimensional K X]
  [AddCommGroup Y] [Module K Y] [FiniteDimensional K Y]
variable {Q : X →ₗ[K] V K →ₗ[K] Y} {v : V K} {S T : Set (V K)}

namespace Band
variable [Infinite K] (A : Band Q v S)
include A

variable (op : OpenLine K S) (ne : S.Nonempty)
    (cap : finrank K (generated Q S) ≤ 12 + finrank K (valueSpan Q v S))
    (four : 4 ≤ finrank K (valueSpan Q v S))
include op ne cap four

theorem projective {f g : V K} (hf : f ∈ S) (hg : g ∈ S)
    (out : ¬values Q v g ≤ values Q v f) {h : V K} (hh : h ∈ S)
    (join : h ∈ (Submodule.span K {f} ⊔ Submodule.span K {g} : Submodule K (V K))) :
    values Q v h ≤ values Q v f ⊔ values Q v g := by
  let P := Submodule.span K {f} ⊔ Submodule.span K {g}
  let U := valueSpan Q v (S ∩ (P : Set (V K)))
  have big : values Q v f < values Q v f ⊔ values Q v g :=
    lt_of_le_not_ge le_sup_left (fun back => out (le_sup_right.trans back))
  have sub : values Q v f ⊔ values Q v g ≤ U := by
    refine sup_le (in_values ⟨hf,?_⟩) (in_values ⟨hg,?_⟩)
    · exact (le_sup_left : Submodule.span K {f} ≤ P) (Submodule.subset_span (Set.mem_singleton f))
    exact (le_sup_right : Submodule.span K {g} ≤ P) (Submodule.subset_span (Set.mem_singleton g))
  have dp : finrank K P ≤ 2 := by
    unfold P
    rw [Submodule.finrank_sup_span_singleton (outside out),
      finrank_span_singleton (show f ≠ 0 from fun e => A.good f hf (by rw [e,zero_dotProduct]))]
  have high : finrank K U ≤ 2 := A.line_bound op ne cap four dp
  have low := Submodule.finrank_lt_finrank_of_lt big
  rw [A.values_dim f hf] at low
  have eq := Submodule.eq_of_le_of_finrank_le sub (by omega)
  exact (in_values (show h ∈ S ∩ (P : Set (V K)) from ⟨hh,join⟩)).trans eq.ge

theorem spread {P : Submodule K (V K)} (live : (S ∩ (P : Set (V K))).Nonempty)
    {f : V K} (hf : f ∈ S) (out : ¬values Q v f ≤ valueSpan Q v (S ∩ (P : Set (V K)))) :
    valueSpan Q v (S ∩ ((P ⊔ Submodule.span K {f} : Submodule K (V K)) : Set (V K))) ≤
      valueSpan Q v (S ∩ (P : Set (V K))) ⊔ values Q v f := by
  obtain ⟨g,hg,gp⟩ := live
  let W := valueSpan Q v (S ∩ (P : Set (V K)))
  apply values_le
  rintro x ⟨hx,xp⟩
  obtain ⟨p,hp,y,hy,rfl⟩ := Submodule.mem_sup.mp xp
  obtain ⟨c,rfl⟩ := Submodule.mem_span_singleton.mp hy
  let B := {t : K | g+t • p ∉ S}
  let D := insert (0 : K) ((fun t : K => t⁻¹) '' B)
  have fin : D.Finite := ((op g hg p).image (fun t : K => t⁻¹)).insert 0
  apply Submodule.map_le_iff_le_comap.mpr
  apply A.specialize_many _ hx g hg D fin
  intro t ht hgood
  have tn : t ≠ 0 := fun e => ht (Or.inl e)
  let u := g + t⁻¹ • p
  have hu : u ∈ S := by_contra (fun h => ht (Or.inr ⟨t⁻¹,h,inv_inv t⟩))
  have up : u ∈ P := P.add_mem gp (P.smul_mem _ hp)
  have us : values Q v u ≤ W := in_values ⟨hu,up⟩
  have inside : p + c • f + t • g ∈
      (Submodule.span K {u} ⊔ Submodule.span K {f} : Submodule K (V K)) := by
    refine Submodule.mem_sup.mpr ⟨t • u,Submodule.mem_span_singleton.mpr ⟨t,rfl⟩,
      c • f,Submodule.mem_span_singleton.mpr ⟨c,rfl⟩,?_⟩
    unfold u
    rw [smul_add,smul_inv_smul₀ tn]
    abel
  have proj := A.projective op ne cap four hu hf (fun e => out (e.trans us)) hgood inside
  exact Submodule.map_le_iff_le_comap.mp (proj.trans (sup_le (us.trans le_sup_left) le_sup_right))

end Band
end
end High39
