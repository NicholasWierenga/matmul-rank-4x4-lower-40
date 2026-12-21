module

public import FiveRequired

@[expose] public section

/-! Two independent maps from at least five dimensions to three
with no common kernel admit a two-space with common image line. -/
namespace Five39
open Module
noncomputable section
variable {K X F : Type*} [Field K] [AddCommGroup X] [Module K X] [FiniteDimensional K X]
    [AddCommGroup F] [Module K F] [FiniteDimensional K F]

theorem shared_values (dx : 5 ≤ finrank K X) (df : finrank K F = 3)
    (A B : X →ₗ[K] F) (free : ∀ x : X, A x = 0 → B x = 0 → x = 0) :
    ∃ x y : X, A x = 0 ∧ B y = 0 ∧ B x = A y ∧ B x ≠ 0 := by
  have big (T : X →ₗ[K] F) : 2 ≤ finrank K T.ker := by
    have d := T.finrank_range_add_finrank_ker
    have h := T.range.finrank_le
    omega
  let a := A.domRestrict B.ker
  let b := B.domRestrict A.ker
  have ai : Function.Injective a := by
    apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    exact fun x h => Subtype.ext (free x.val h x.property)
  have bi : Function.Injective b := by
    apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    exact fun x h => Subtype.ext (free x.val x.property h)
  have dim := Submodule.finrank_sup_add_finrank_inf_eq a.range b.range
  rw [LinearMap.finrank_range_of_inj ai,LinearMap.finrank_range_of_inj bi] at dim
  have nz : a.range ⊓ b.range ≠ ⊥ := by
    intro e
    have hi := (a.range ⊔ b.range).finrank_le
    rw [e,finrank_bot] at dim
    have x := big A
    have y := big B
    omega
  obtain ⟨_,⟨⟨y,rfl⟩,⟨x,hx⟩⟩,ny⟩ := (Submodule.ne_bot_iff _).mp nz
  exact ⟨x.val,y.val,x.property,y.property,hx,fun e => ny (hx.symm.trans e)⟩

theorem shared_line (dx : 5 ≤ finrank K X) (df : finrank K F = 3)
    (Y : Submodule K (X →ₗ[K] F)) (dy : finrank K Y = 2)
    (free : ∀ x : X, (∀ T ∈ Y, T x = 0) → x = 0) :
    ∃ N : Submodule K X, finrank K N = 2 ∧
      ∃ g : F, g ≠ 0 ∧ ∀ T ∈ Y, ∀ x ∈ N, T x ∈ Submodule.span K {g} := by
  obtain ⟨A,am,an⟩ := Y.ne_bot_iff.mp (by intro e;rw [e,finrank_bot] at dy;omega)
  have bad : ¬Y ≤ Submodule.span K {A} := by
    intro h
    have hi := Submodule.finrank_mono h
    rw [dy,finrank_span_singleton an] at hi
    omega
  obtain ⟨B,bm,bn⟩ := Set.not_subset.mp bad
  have eq : Submodule.span K {A} ⊔ Submodule.span K {B} = Y := by
    apply Submodule.eq_of_le_of_finrank_le
    · exact sup_le ((Submodule.span_singleton_le_iff_mem _ _).mpr am)
        ((Submodule.span_singleton_le_iff_mem _ _).mpr bm)
    rw [Submodule.finrank_sup_span_singleton bn,finrank_span_singleton an,dy]
  have combo (T : X →ₗ[K] F) (ht : T ∈ Y) : ∃ a b : K, T = a • A+b • B := by
    obtain ⟨x,hx,y,hy,rfl⟩ := Submodule.mem_sup.mp (eq.ge ht)
    obtain ⟨a,rfl⟩ := Submodule.mem_span_singleton.mp hx
    obtain ⟨b,rfl⟩ := Submodule.mem_span_singleton.mp hy
    exact ⟨a,b,rfl⟩
  have f (v : X) (ha : A v = 0) (hb : B v = 0) : v = 0 := by
    apply free
    intro T ht
    obtain ⟨a,b,rfl⟩ := combo T ht
    simp [ha,hb]
  obtain ⟨x,y,ax,by',xy,nz⟩ := shared_values dx df A B f
  have xn : x ≠ 0 := fun e => nz (by rw [e,map_zero])
  have out : y ∉ Submodule.span K {x} := by
    intro h
    obtain ⟨r,rfl⟩ := Submodule.mem_span_singleton.mp h
    exact nz (by rw [xy,map_smul,ax,smul_zero])
  refine ⟨Submodule.span K {x} ⊔ Submodule.span K {y},
    by rw [Submodule.finrank_sup_span_singleton out,finrank_span_singleton xn],B x,nz,?_⟩
  intro T ht z hz
  obtain ⟨a,b,rfl⟩ := combo T ht
  obtain ⟨u,hu,v,hv,rfl⟩ := Submodule.mem_sup.mp hz
  obtain ⟨r,rfl⟩ := Submodule.mem_span_singleton.mp hu
  obtain ⟨s,rfl⟩ := Submodule.mem_span_singleton.mp hv
  simp only [LinearMap.add_apply,LinearMap.smul_apply,map_add,map_smul,ax,by',← xy,smul_zero,zero_add,add_zero]
  exact Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.smul_mem _ _
    (Submodule.subset_span (Set.mem_singleton _)))) (Submodule.smul_mem _ _ (Submodule.smul_mem _ _
    (Submodule.subset_span (Set.mem_singleton _))))

end
end Five39
