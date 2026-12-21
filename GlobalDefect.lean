module

public import BroadSlice

@[expose] public section

/-! Defects in fixed coordinates. The fibre at any center is its
projected conductor, independent of the choice of incident unit. -/
namespace High39
open Matrix Module MMRank Projection44 Rank38 Square39 Moving39 Rank344 Five39
noncomputable section
variable {K I : Type*} [Field K] [Fintype I]
variable {a : Square K I} {η : V K} {J : Chart K} {u : P3 K}
variable {S : Set (V K)} {f g r s : V K}

def globalDefect (a : Square K I) (η : V K) :
    (I → K) →ₗ[K] V K →ₗ[K] QuotB a η where
  toFun z := (B0 a η).mkQ.comp ((LinearMap.mulRight K z).comp (words a η))
  map_add' := by
    intro x y
    apply LinearMap.ext
    intro u
    change (B0 a η).mkQ (words a η u * (x+y)) =
      (B0 a η).mkQ (words a η u * x) + (B0 a η).mkQ (words a η u * y)
    rw [mul_add,map_add]
  map_smul' := by
    intro c x
    apply LinearMap.ext
    intro u
    change (B0 a η).mkQ (words a η u * (c • x)) =
      c • (B0 a η).mkQ (words a η u * x)
    rw [mul_smul_comm,map_smul]

theorem global_fibre (a : Square K I) (η f : V K) :
    fibre (globalDefect a η) f = atZ a η f := by
  ext z
  rw [atZ_iff]
  exact ⟨fun h u hu => (Submodule.Quotient.mk_eq_zero _).mp (h u hu),
    fun h u hu => (Submodule.Quotient.mk_eq_zero _).mpr (h u hu)⟩

theorem global_ker (hn : η ≠ 0) : (globalDefect a η).ker = fullZ a η := by
  ext z
  rw [fullZ_iff _ _ hn,LinearMap.mem_ker]
  exact ⟨fun h u => (Submodule.Quotient.mk_eq_zero _).mp (DFunLike.congr_fun h u),
    fun h => LinearMap.ext (fun u => (Submodule.Quotient.mk_eq_zero _).mpr (h u))⟩

abbrev incoming (a : Square K I) (η r : V K) :=
  (B0 a η).comap (LinearMap.mulLeft K (words a η r))

abbrev localDefect (a : Square K I) (η r : V K) :=
  (globalDefect a η).domRestrict (incoming a η r)

theorem local_fibre (a : Square K I) (η : V K) (h : f ⬝ᵥ r = 0) :
    (fibre (localDefect a η r) f).map (incoming a η r).subtype = atZ a η f := by
  rw [← global_fibre]
  ext z
  constructor
  · rintro ⟨x,hx,rfl⟩
    exact hx
  intro hx
  exact ⟨⟨z,(Submodule.Quotient.mk_eq_zero (B0 a η)).mp (hx r h)⟩,hx,rfl⟩

theorem local_values (a : Square K I) (η v : V K) (h : f ⬝ᵥ r = 0) :
    values (localDefect a η r) v f = values (globalDefect a η) v f := by
  rw [values,values,global_fibre,← local_fibre a η h,← Submodule.map_comp]
  rfl

theorem local_core (hn : η ≠ 0) (r : V K) :
    finrank K (localDefect a η r).ker = finrank K (fullZ a η) := by
  have eq : (localDefect a η r).ker.map (incoming a η r).subtype = (globalDefect a η).ker := by
    ext z
    constructor
    · rintro ⟨x,hx,rfl⟩
      exact hx
    intro h
    have hr : words a η r * z ∈ B0 a η :=
      (Submodule.Quotient.mk_eq_zero (B0 a η)).mp (DFunLike.congr_fun (LinearMap.mem_ker.mp h) r)
    exact ⟨⟨z,hr⟩,h,rfl⟩
  rw [← global_ker hn,← eq,Submodule.finrank_map_subtype_eq]

def Live (a : Square K I) (η r : V K) : Prop := ∀ i, words a η r i ≠ 0

theorem incoming_eq (live : Live a η r) :
    (incoming a η r).map (LinearMap.mulLeft K (words a η r)) = B0 a η := by
  apply le_antisymm (Submodule.map_comap_le _ _)
  intro z hz
  let y := fun i => z i / words a η r i
  have e : words a η r * y = z := by
    funext i
    exact mul_div_cancel₀ (z i) (live i)
  exact ⟨y,show words a η r * y ∈ B0 a η from e.symm ▸ hz,e⟩

theorem incoming_dim (hn : η ≠ 0) (live : Live a η r) : finrank K (incoming a η r) = 12 := by
  have inject : Function.Injective (LinearMap.mulLeft K (words a η r)) := by
    intro x y e
    funext i
    exact mul_left_cancel₀ (live i) (congrFun e i)
  have h := (Submodule.equivMapOfInjective _ inject (incoming a η r)).finrank_eq
  rwa [incoming_eq live,b_dim _ _ hn] at h

end
end High39
