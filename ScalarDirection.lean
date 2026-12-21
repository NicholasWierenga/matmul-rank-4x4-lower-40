module

public import CodimensionOne

@[expose] public section

/-! A multiplier preserving D acts by a scalar in the
codimension-one case. -/
namespace Rank39
open Module
noncomputable section
variable {K I : Type*} [Field K] [Fintype I] [IsAlgClosed K]
variable (M D E : Submodule K (I → K))

theorem common_zero (hm : finrank K M = 3) (one : (1 : I → K) ∈ M)
    (h : D ≤ E) (eq : M*D = E) (small : finrank K E ≤ finrank K D + 1)
    (fresh : noInvariant M E) (dn : D ≠ ⊥) :
    ∃ m ∈ M, m ≠ 0 ∧ ∀ d ∈ D, m*d = 0 := by
  obtain ⟨y,hy,non,stay⟩ := stable_direction M D E hm h eq small fresh dn
  let A : End K D := ((LinearMap.mulLeft K y).domRestrict D).codRestrict D
    (fun d => stay _ d.property)
  let _ : Nontrivial D := Submodule.nontrivial_iff_ne_bot.mpr dn
  obtain ⟨r,hr⟩ := A.exists_eigenvalue
  obtain ⟨d,hd⟩ := hr.exists_hasEigenvector
  let m := y - r • (1 : I → K)
  have mm : m ∈ M := M.sub_mem hy (M.smul_mem r one)
  have mn : m ≠ 0 := fun he => non (Submodule.mem_span_singleton.mpr ⟨r,(sub_eq_zero.mp he).symm⟩)
  let N := D ⊓ (LinearMap.mulLeft K m).ker
  have nd : d.val ∈ N := by
    refine ⟨d.property,?_⟩
    change (y - r • (1 : I → K))*d.val = 0
    rw [sub_mul,smul_mul_assoc,one_mul,sub_eq_zero]
    exact congrArg Subtype.val hd.apply_eq_smul
  have sub : N ≤ E := inf_le_left.trans h
  have ex : ∃ z ∈ M, ∃ x ∈ N, z*x ∉ D := by
    by_contra! bad
    have inv : M*N ≤ N := by
      apply Submodule.mul_le.mpr
      intro z hz x hx
      refine ⟨bad z hz x hx,?_⟩
      change m*(z*x) = 0
      rw [mul_left_comm,show m*x = 0 from hx.2,mul_zero]
    have no := fresh _ sub inv
    rw [no] at nd
    exact hd.2 (Subtype.ext nd)
  obtain ⟨z,hz,x,hx,out⟩ := ex
  let U := D.map (LinearMap.mulLeft K m)
  have ud : U ≤ D := by
    rintro _ ⟨v,hv,rfl⟩
    change (y-r • (1 : I → K))*v ∈ D
    rw [sub_mul,smul_mul_assoc,one_mul]
    exact D.sub_mem (stay v hv) (D.smul_mem r hv)
  have inv : M*U ≤ U := by
    apply Submodule.mul_le.mpr
    rintro v hv _ ⟨s,hs,rfl⟩
    obtain ⟨c,hc⟩ := extra_direction D E h small _ (eq.le (Submodule.mul_mem_mul hz hx.1))
      out _ (eq.le (Submodule.mul_mem_mul hv hs))
    refine ⟨_,hc,?_⟩
    change m*(v*s - c • (z*x)) = v*(m*s)
    rw [mul_sub,mul_smul_comm,mul_left_comm m z,show m*x = 0 from hx.2,
      mul_zero,smul_zero,sub_zero,mul_left_comm]
  have bot := fresh _ (ud.trans h) inv
  refine ⟨m,mm,mn,?_⟩
  intro s hs
  have mem : m*s ∈ U := Submodule.mem_map_of_mem hs
  rw [bot] at mem
  exact mem

end
end Rank39
