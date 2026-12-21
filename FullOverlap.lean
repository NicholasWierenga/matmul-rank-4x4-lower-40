module

public import NoModule39

@[expose] public section

/-! At product dimension at most twice the conductor dimension,
two nonzero multipliers must have intersecting active supports.
Otherwise multiplication by one has image equal to its products
with the conductor, forcing a nonzero word killed by the other. -/
namespace Square39
open Module MMRank Projection44
noncomputable section
variable {K I : Type*} [Field K] [Fintype I]

theorem intersect_on (M D N : Submodule K (I → K))
    (one : (1 : I → K) ∈ M) (exactD : D = conductor N M) (dn : D ≠ ⊥)
    (no : ∀ m ∈ M, ∀ w ∈ D, m*w = 0 → m = 0 ∨ w = 0)
    (cap : finrank K (M*D) ≤ 2 * finrank K D)
    (m n : I → K) (hm : m ∈ M) (hn : n ∈ M) (mn : m ≠ 0) (nn : n ≠ 0) :
    ∃ i, active D i ∧ m i ≠ 0 ∧ n i ≠ 0 := by
  by_contra! disj
  let E := M*D
  let F := (LinearMap.mulLeft K m).domRestrict E
  let L (x : I → K) := D.map (LinearMap.mulLeft K x)
  have dim (x : I → K) (hx : x ∈ M) (xn : x ≠ 0) : finrank K (L x) = finrank K D := by
    have inj : Function.Injective ((LinearMap.mulLeft K x).domRestrict D) := by
      apply LinearMap.ker_eq_bot.mp
      apply LinearMap.ker_eq_bot'.mpr
      intro d hd
      exact Subtype.ext ((no _ hx _ d.property hd).resolve_left xn)
    unfold L
    rw [← LinearMap.range_domRestrict,LinearMap.finrank_range_of_inj inj]
  have zero (d : I → K) (hd : d ∈ D) : m*(n*d) = 0 := by
    funext i
    change m i * (n i * d i) = 0
    by_cases hm0 : m i = 0
    · rw [hm0,zero_mul]
    by_cases hd0 : d i = 0
    · rw [hd0,mul_zero,mul_zero]
    rw [disj i ⟨_,hd,hd0⟩ hm0,zero_mul,mul_zero]
  have ker : L n ≤ F.ker.map E.subtype := by
    rintro _ ⟨d,hd,rfl⟩
    exact ⟨⟨n*d,Submodule.mul_mem_mul hn hd⟩,zero d hd,rfl⟩
  have lower := Submodule.finrank_mono ker
  rw [dim n hn nn,Submodule.finrank_map_subtype_eq] at lower
  have sub : L m ≤ F.range := by
    rintro _ ⟨d,hd,rfl⟩
    exact ⟨⟨d,le_mul_of_one_mem _ _ one hd⟩,rfl⟩
  have eq : L m = F.range := by
    apply Submodule.eq_of_le_of_finrank_le sub
    have ht := F.finrank_range_add_finrank_ker
    rw [dim _ hm mn]
    change finrank K E ≤ 2 * finrank K D at cap
    omega
  obtain ⟨d,hd,d0⟩ := D.ne_bot_iff.mp dn
  have mem : m*d ∈ D := by
    rw [exactD,mem_conductor]
    intro y hy
    rw [mul_left_comm]
    have h : m*(y*d) ∈ F.range := ⟨⟨_,Submodule.mul_mem_mul hy hd⟩,rfl⟩
    obtain ⟨z,hz,e⟩ := eq.ge h
    have subN : E ≤ N := by unfold E;rw [exactD];exact mul_conductor_le _ _
    exact subN (e ▸ Submodule.mul_mem_mul hm hz)
  have bad := (no _ hn _ mem (by rw [mul_left_comm];exact zero _ hd)).resolve_left nn
  exact d0 ((no _ hm _ hd bad).resolve_left mn)

variable (a : Square K I) (η : V K) (J : Chart K)

theorem full_overlap [Infinite K] (hn : a.toCoefficients.NonzeroTerms) (R : Test K)
    (fr : Frame a η J R) (hr : Fintype.card I = 38)
    (d3 : finrank K (Rank344.D a η) = 3) (e6 : finrank K (Rank344.E a η) = 6) :
    Rank38.overlap (fun i : {i | active (Rank344.D a η) i} => pts a η i.val) := by
  intro φ ψ hφ hψ
  obtain ⟨h1,n1⟩ := full_eval a η fr.hη φ hφ
  obtain ⟨h2,n2⟩ := full_eval a η fr.hη ψ hψ
  have one := M_sub a η J fr.h1
  have no := full_nozero38 a hn η fr.hη one fr.hgen hr.le
  have low : Rank344.D a η ≠ ⊥ := Submodule.one_le_finrank_iff.mp (by omega)
  obtain ⟨i,hi,hx,hy⟩ := intersect_on _ _ _ one rfl low no
    (show finrank K (Rank344.E a η) ≤ 2 * finrank K (Rank344.D a η) by omega)
    _ _ h1 h2 n1 n2
  exact ⟨⟨i,hi⟩,hx,hy⟩

end
end Square39
