module

public import AllActive

@[expose] public section

/-! A set of three readings on one component has rank at most two
in the full lifted space. -/
namespace High39.Last
open Matrix Module MMRank Projection44 Rank38 Square39 Moving39 Rank344 Five39 High39.Growth
noncomputable section
variable {K I : Type*} [Field K] [Fintype I]
variable {a : Square K I} {η : V K} {J : Chart K} {u : P3 K}
variable {S : Set (V K)} {f g r s : V K}
variable {v : V K}


abbrev readThree (K : Type*) [Field K] (i j k : I) : (I → K) →ₗ[K] K × K × K :=
  (LinearMap.proj i).prod ((LinearMap.proj j).prod (LinearMap.proj k))

omit [Fintype I] in
theorem image_growth {E L : Submodule K (I → K)} [FiniteDimensional K (I → K)]
    (le : E < L) (small : finrank K L ≤ finrank K E + 1)
    (T : (I → K) →ₗ[K] K × K × K) :
    finrank K (L.map T) ≤ finrank K (E.map T) + 1 := by
  obtain ⟨x,hx,out⟩ := IsConcreteLE.exists_of_lt le
  let P := Submodule.span K {x}
  have xn : x ≠ 0 := fun h => out (h.symm ▸ E.zero_mem)
  have eq : E ⊔ P = L := Submodule.eq_of_le_of_finrank_le
    (sup_le le.le ((Submodule.span_singleton_le_iff_mem _ _).mpr hx))
    (by unfold P; rwa [Submodule.finrank_sup_span_singleton out])
  have high := (Submodule.finrank_map_le T P).trans_eq (finrank_span_singleton xn)
  have add := Submodule.finrank_sup_add_finrank_inf_eq (E.map T) (P.map T)
  rw [← eq,Submodule.map_sup]
  omega

namespace Setting
variable [Infinite K] (A : Setting a η S v)
include A

theorem read_cap (hr : Fintype.card I = 38) (varies : finrank K (defects a η S v) ≠ 1)
    (tr : Triples a η) (l i j k : I)
    (hi : i ∈ coordinateComponent (sat a η S v) l)
    (hj : j ∈ coordinateComponent (sat a η S v) l)
    (hk : k ∈ coordinateComponent (sat a η S v) l) :
    finrank K ((lifted a η S v).map (readThree K i j k)) ≤ 2 := by
  classical
  let E := sat a η S v
  let N := lifted a η S v
  let G := coordinateComponent E l
  let T := readThree K i j k
  have part : E.map T ≤ (coordinateSection K N G).map T := by
    rintro _ ⟨x,hx,rfl⟩
    have px := coordinateComponent_stable E l x hx
    refine ⟨coordinateProjection K G x,mem_coordinateSection.mpr ⟨sat_le px,?_⟩,?_⟩
    · intro z hz
      simp [hz]
    change (coordinateProjection K G x i,coordinateProjection K G x j,coordinateProjection K G x k) =
      (x i,x j,x k)
    simp [G,hi,hj,hk,E]
  have lo : finrank K (E.map T) ≤ 1 := (Submodule.finrank_mono part).trans
    ((Submodule.finrank_map_le _ _).trans
      (A.class_cap hr (A.all_small hr varies tr l) i hi))
  exact (image_growth (A.proper hr varies tr) (A.near_sat varies) T).trans
    (Nat.add_le_add_right lo 1)

end Setting
end
end High39.Last
