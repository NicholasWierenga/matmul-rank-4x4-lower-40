module

public import FiveRequired

@[expose] public section

/-! Commuting operators singled out by a hyperplane without a
simultaneous eigenvector. All invariant subspaces inside that
hyperplane are zero. -/
namespace Five39
open Module Rank38
noncomputable section
variable {K S : Type*} [Field K] [IsAlgClosed K]
  [AddCommGroup S] [Module K S] [FiniteDimensional K S]
variable (A B : End K S) (R : Submodule K S)

def Avoids : Prop :=
  ∀ x ∈ R, ∀ c d : K, A x = c • x → B x = d • x → x = 0

variable (avoid : Avoids A B R)
include avoid

theorem comm_of_avoids (dim : finrank K R + 1 = finrank K S)
    (comm : ∀ x ∈ R, A (B x) = B (A x)) :
    ∀ x, A (B x) = B (A x) := by
  let C := A.comp B - B.comp A
  have sub : R ≤ C.ker := fun x hx => LinearMap.mem_ker.mpr (sub_eq_zero.mpr (comm _ hx))
  have low := Submodule.finrank_mono sub
  have h := C.finrank_range_add_finrank_ker
  let _ : Nontrivial S := Module.nontrivial_of_finrank_pos (by omega : 0 < finrank K S)
  obtain ⟨x,c,d,hx,ha,hb⟩ := eigen_rank_one A B C.range (by omega)
    (fun y => ⟨y,rfl⟩)
  have hxk : x ∈ C.ker := by
    change A (B x) - B (A x) = 0
    rw [hb,ha,map_smul,map_smul,ha,hb,smul_comm,sub_self]
  have hne : R ≠ C.ker := fun he => hx (avoid x (he.ge hxk) _ _ ha hb)
  have lt := Submodule.finrank_lt_finrank_of_lt (lt_of_le_of_ne sub hne)
  have zero := LinearMap.range_eq_bot.mp
    (Submodule.finrank_eq_zero.mp (by omega : finrank K C.range = 0))
  intro x
  exact sub_eq_zero.mp (DFunLike.congr_fun zero x)

theorem no_subspace (comm : ∀ x, A (B x) = B (A x))
    (W : Submodule K S) (wa : ∀ x ∈ W, A x ∈ W) (wb : ∀ x ∈ W, B x ∈ W)
    (inc : W ≤ R) : W = ⊥ := by
  by_contra hw
  let _ : Nontrivial W := Submodule.nontrivial_iff_ne_bot.mpr hw
  let A' : End K W := A.restrict wa
  let B' : End K W := B.restrict wb
  obtain ⟨x,c,d,hx,h1,h2⟩ := eigen_commuting A' B' (fun y => Subtype.ext (comm y.val))
  exact hx (Subtype.ext (avoid x.val (inc x.property) c d
    (congrArg Subtype.val h1) (congrArg Subtype.val h2)))

theorem central_zero (comm : ∀ x, A (B x) = B (A x))
    (T : End K S) (ta : ∀ x, A (T x) = T (A x)) (tb : ∀ x, B (T x) = T (B x))
    (inc : ∀ x, T x ∈ R) : T = 0 := by
  apply LinearMap.range_eq_bot.mp
  apply no_subspace A B R avoid comm
  · rintro _ ⟨x,rfl⟩
    exact ⟨A x,(ta x).symm⟩
  · rintro _ ⟨x,rfl⟩
    exact ⟨B x,(tb x).symm⟩
  · rintro _ ⟨x,rfl⟩
    exact inc x

theorem central_scalar (dim : finrank K R + 1 = finrank K S) (comm : ∀ x, A (B x) = B (A x))
    (T : End K S) (ta : ∀ x, A (T x) = T (A x)) (tb : ∀ x, B (T x) = T (B x))
    (inc : ∀ x ∈ R, T x ∈ R) : ∃ c : K, ∀ x, T x = c • x := by
  have ne : ¬ (⊤ : Submodule K S) ≤ R := fun h => by
    have ht := Submodule.finrank_mono h
    rw [finrank_top] at ht
    omega
  obtain ⟨x,_,hn⟩ := Set.not_subset.mp ne
  have eq : R ⊔ Submodule.span K {x} = ⊤ :=
    Submodule.eq_top_of_finrank_eq (by rw [Submodule.finrank_sup_span_singleton hn,dim])
  have decomp (y : S) : ∃ r ∈ R, ∃ c : K, y = r + c • x := by
    obtain ⟨r,hr,s,hs,e⟩ := Submodule.mem_sup.mp (eq.ge (show y ∈ (⊤ : Submodule K S) from trivial))
    obtain ⟨c,rfl⟩ := Submodule.mem_span_singleton.mp hs
    exact ⟨r,hr,c,e.symm⟩
  obtain ⟨r,hr,c,hc⟩ := decomp (T x)
  refine ⟨c,fun y => sub_eq_zero.mp ?_⟩
  suffices T - c • LinearMap.id = 0 from DFunLike.congr_fun this y
  apply central_zero A B R avoid comm
  · intro v
    simp only [LinearMap.sub_apply,LinearMap.smul_apply,LinearMap.id_apply,map_sub,map_smul,ta]
  · intro v
    simp only [LinearMap.sub_apply,LinearMap.smul_apply,LinearMap.id_apply,map_sub,map_smul,tb]
  · intro v
    obtain ⟨z,hz,t,rfl⟩ := decomp v
    change T (z + t • x) - c • (z + t • x) ∈ R
    rw [map_add,map_smul,hc,smul_add,smul_add,smul_comm t c,← add_assoc,add_sub_add_right_eq_sub]
    exact R.sub_mem (R.add_mem (inc z hz) (R.smul_mem t hr)) (R.smul_mem c hz)

end
end Five39
