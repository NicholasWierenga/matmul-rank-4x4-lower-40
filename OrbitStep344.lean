module

public import OrbitFour344

@[expose] public section

/-! Every proper invariant space sits in a shifted range of
codimension one, with controlled inverse image. -/
namespace Rect33.Orbit
open Module
noncomputable section
variable {K W F : Type*} [Field K] [AddCommGroup W] [Module K W] [FiniteDimensional K W]
variable [AddCommGroup F] [Module K F] [FiniteDimensional K F]

variable {X : End K W} {b : W} (h : Cyclic X b)
include h

theorem cover [IsAlgClosed K] (L : Submodule K W) (hs : Stable X L) (size : finrank K L ≤ 3) :
    ∃ c : K, L ≤ (minus X c).range ∧ finrank K (minus X c).range = 3 := by
  have hn : L ≠ ⊤ := by
    intro e
    rw [e,finrank_top,h.dim] at size
    omega
  obtain ⟨u,_,hu⟩ := IsConcreteLE.exists_of_lt (lt_top_iff_ne_top.mpr hn)
  obtain ⟨f,fn,kill⟩ := Submodule.exists_le_ker_of_notMem hu
  let N := L.dualAnnihilator
  have nz : N ≠ ⊥ := N.ne_bot_iff.mpr ⟨f,(L.mem_dualAnnihilator _).mpr (fun x hx => kill hx),fun e => fn (DFunLike.congr_fun e u)⟩
  let _ : Nontrivial N := Submodule.nontrivial_iff_ne_bot.mpr nz
  have stable (l : N) : X.dualMap l.val ∈ N := (L.mem_dualAnnihilator _).mpr
    (fun _ hx => (L.mem_dualAnnihilator _).mp l.property _ (hs _ hx))
  let T : End K N := (X.dualMap.domRestrict N).codRestrict N stable
  obtain ⟨c,hc⟩ := End.exists_eigenvalue (K:=K) (V:=N) T
  obtain ⟨l,hl⟩ := hc.exists_hasEigenvector
  have ln : l.val ≠ 0 := fun e => hl.2 (Subtype.ext e)
  have into : (minus X c).range ≤ l.val.ker := by
    rintro _ ⟨x,rfl⟩
    rw [LinearMap.mem_ker,subtract,map_sub,map_smul,sub_eq_zero]
    exact DFunLike.congr_fun (congrArg Subtype.val hl.apply_eq_smul) x
  have d := Module.Dual.finrank_ker_add_one_of_ne_zero ln
  have cap := ray_dim h c
  have sz := (minus X c).finrank_range_add_finrank_ker
  have eq := Submodule.eq_of_le_of_finrank_le into (by omega)
  rw [h.dim] at d
  exact ⟨c,by rw [eq];exact fun x hx => (L.mem_dualAnnihilator _).mp l.property x hx,by rw [eq];omega⟩

theorem pre_dim (L : Submodule K W) (c : K) :
    finrank K (L.comap (minus X c)) ≤ finrank K L + 1 := by
  let D := L.comap (minus X c)
  let T := (minus X c).domRestrict D
  have sub : T.range ≤ L := by
    rintro _ ⟨x,rfl⟩
    exact x.property
  have sub' : T.ker.map D.subtype ≤ (minus X c).ker := by
    rintro _ ⟨x,hx,rfl⟩
    exact hx
  have lo := Submodule.finrank_mono sub
  have hi := (Submodule.finrank_mono sub').trans (ray_dim h c)
  rw [Submodule.finrank_map_subtype_eq] at hi
  have sz := T.finrank_range_add_finrank_ker
  change finrank K D ≤ _
  omega

omit h [FiniteDimensional K W] in
theorem pre_stable {L : Submodule K W} (hs : Stable X L) (c : K) :
    Stable X (L.comap (minus X c)) := by
  intro x hx
  change minus X c (X x) ∈ L
  rw [← switch]
  exact hs _ hx

end
end Rect33.Orbit
#print axioms Rect33.Orbit.cover
#print axioms Rect33.Orbit.pre_dim
