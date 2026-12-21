module

public import ChartInj

@[expose] public section

/-! Fix a plane containing an injective row. Its singular points
are finite, and any chart through the plane carrying a blocked
two-space must meet one of those points. -/
namespace High39.Planes
open Matrix Module MMRank Projection44 Rank38 Square39 Moving39 Rank344 Five39
noncomputable section
variable {K Y : Type*} [Field K] [AddCommGroup Y] [Module K Y] [FiniteDimensional K Y]

variable (Q : V K →ₗ[K] V K →ₗ[K] Y)
variable {x y f g b : V K}

abbrev pairSpace (x y : V K) := (Submodule.span K {x} ⊔ Submodule.span K {y} : Submodule K (V K))

theorem pair_mem (hx : f ⬝ᵥ x = 0) (hy : f ⬝ᵥ y = 0) :
    pairSpace x y ≤ coordinateHyperplane f :=
  sup_le ((Submodule.span_singleton_le_iff_mem _ _).mpr hx)
    ((Submodule.span_singleton_le_iff_mem _ _).mpr hy)

theorem choose_pair (fn : f ≠ 0) (xn : x ≠ 0) (fx : f ⬝ᵥ x = 0) :
    ∃ y g : V K, y ∉ Submodule.span K {x} ∧ f ⬝ᵥ y = 0 ∧ g ∉ Submodule.span K {f} ∧
      g ⬝ᵥ x = 0 ∧ g ⬝ᵥ y = 0 ∧
      coordinateHyperplane f ⊓ coordinateHyperplane g = pairSpace x y := by
  obtain ⟨y,yo,fy,_⟩ := choose_axis xn fn fn
  have yn : y ≠ 0 := fun h => yo (by rw [h];exact Submodule.zero_mem _)
  obtain ⟨g,go,hx,hy⟩ := choose_axis fn xn yn
  have gx := (dotProduct_comm _ _).trans hx
  have gy := (dotProduct_comm _ _).trans hy
  refine ⟨y,g,yo,fy,go,gx,gy,?_⟩
  have strict : (coordinateHyperplane f ⊓ coordinateHyperplane g : Submodule K (V K)) <
      coordinateHyperplane f := by
    obtain ⟨z,hz,zf⟩ := unit_separate g f go
    apply lt_of_le_not_ge inf_le_left
    intro h
    have kill : g ⬝ᵥ z = 0 := (h ((dotProduct_comm _ _).trans zf)).2
    rw [dotProduct_comm,hz] at kill
    exact one_ne_zero kill
  have le := Submodule.finrank_lt_finrank_of_lt strict
  have dim : finrank K (coordinateHyperplane f) = 3 := Nat.add_right_cancel (hyper_dim _ fn)
  symm
  apply Submodule.eq_of_le_of_finrank_le (le_inf (pair_mem fx fy) (pair_mem gx gy))
  rw [pairSpace,Submodule.finrank_sup_span_singleton yo,finrank_span_singleton xn]
  exact Nat.le_of_lt_succ (le.trans_eq dim)

abbrev drops (x y : V K) :=
  {c : K | finrank K (Q y - c • Q x).range < finrank K (Q x).range}

omit [FiniteDimensional K Y] in
theorem forced_drop (fn : f ≠ 0) (inj : Function.Injective (Q x))
    (yo : y ∉ Submodule.span K {x}) (fx : f ⬝ᵥ x = 0) (fy : f ⬝ᵥ y = 0)
    (bn : b ≠ 0) (db : 2 ≤ finrank K (inside Q f b)) :
    ∃ c ∈ drops Q x y, Q (y-c • x) b = 0 := by
  have xn : x ≠ 0 := by
    intro e
    exact bn (inj (by rw [e,map_zero];rfl))
  let P := pairSpace x y
  have dp : finrank K P = 2 := by
    unfold P pairSpace
    rw [Submodule.finrank_sup_span_singleton yo,finrank_span_singleton xn]
  let L := inside Q f b
  have sub : P ⊔ L ≤ coordinateHyperplane f := sup_le (pair_mem fx fy) inf_le_left
  have hi := Submodule.finrank_mono sub
  have df : finrank K (coordinateHyperplane f) = 3 := Nat.add_right_cancel (hyper_dim _ fn)
  have d := Submodule.finrank_sup_add_finrank_inf_eq P L
  have ne : P ⊓ L ≠ ⊥ := by
    intro e
    rw [e,finrank_bot] at d
    exact (show ∀ p q s t : ℕ, s+0 = p+q → s ≤ t → t=3 → p=2 → 2 ≤ q → False by omega)
      _ _ _ _ d hi df dp db
  obtain ⟨v,⟨pv,lv⟩,vn⟩ := (Submodule.ne_bot_iff _).mp ne
  obtain ⟨_,px,_,py,eq⟩ := Submodule.mem_sup.mp pv
  obtain ⟨a,rfl⟩ := Submodule.mem_span_singleton.mp px
  obtain ⟨t,rfl⟩ := Submodule.mem_span_singleton.mp py
  have kill : Q v b = 0 := lv.2
  have tn : t ≠ 0 := by
    intro e
    rw [e,zero_smul,add_zero] at eq
    have an : a ≠ 0 := fun z => vn (by rw [← eq,z,zero_smul])
    rw [← eq,map_smul,LinearMap.smul_apply] at kill
    exact bn (inj (((smul_eq_zero.mp kill).resolve_left an).trans (map_zero _).symm))
  let c := -a / t
  have hv : t • (y-c • x) = v := by
    rw [smul_sub,smul_smul,show t*c = -a from mul_div_cancel₀ _ tn,
      neg_smul,sub_neg_eq_add,add_comm,eq]
  rw [← hv,map_smul,LinearMap.smul_apply] at kill
  have z := (smul_eq_zero.mp kill).resolve_left tn
  refine ⟨c,?_,z⟩
  rw [map_sub,map_smul] at z
  have nz := Submodule.one_le_finrank_iff.mpr
    ((Q y - c • Q x).ker.ne_bot_iff.mpr ⟨b,z,bn⟩)
  have r := (Q y - c • Q x).finrank_range_add_finrank_ker
  change finrank K (Q y - c • Q x).range < finrank K (Q x).range
  rw [LinearMap.finrank_range_of_inj inj]
  omega

end
end High39.Planes
