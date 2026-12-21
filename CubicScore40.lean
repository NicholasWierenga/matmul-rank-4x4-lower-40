module

public import CubicPair40

@[expose] public section

/-! Count the possible observations of symmetrizers on the
moment space by annihilating the cubic multiples of its kernel. -/
namespace Length39.Small.Pin
open Matrix Module MMRank Projection44 Polynomial Forms Rank38 Square39 Moving39 High39
noncomputable section
variable {K : Type*} [Field K] {U : Submodule K K[X]}


variable {P : Type*} [AddCommGroup P] [Module K P]
variable {p : P →ₗ[K] K[X]} {L : K[X] →ₗ[K] V K} {E : Submodule K (P →ₗ[K] V K)}

def visible (L : K[X] →ₗ[K] V K) (E : Submodule K (P →ₗ[K] V K)) :
    E →ₗ[K] (P → J K 7 → K) :=
  LinearMap.pi (fun u => LinearMap.pi (fun z =>
    (dotProductBilin K K (L z.val)).comp ((LinearMap.applyₗ u).domRestrict E)))

theorem visible_val (D : E) (u : P) (z : J K 7) :
    visible L E D u z = D.val u ⬝ᵥ L z.val := dotProduct_comm (L z.val) (D.val u)

def lifted (sub : ∀ x, p x ∈ H K 3) : Dual K (J K 10) →ₗ[K] (P → J K 7 → K) :=
  LinearMap.pi fun x => LinearMap.pi fun h =>
    LinearMap.applyₗ (⟨p x*h.val,Forms.mul (n:=3) (m:=7) (sub x) h.property⟩ : J K 10)

def raw (U : Submodule K K[X]) (p : P →ₗ[K] K[X]) :=
  ⨆ x : P, U.map (times (p x))

theorem raw_sub (sub : ∀ x, p x ∈ H K 3) (inc : U ≤ H K 7) : raw U p ≤ H K 10 := by
  apply iSup_le
  rintro x _ ⟨z,hz,rfl⟩
  exact Forms.mul (n:=3) (m:=7) (sub x) (inc hz)

theorem raw_fin (sub : ∀ x, p x ∈ H K 3) (inc : U ≤ H K 7) :
    FiniteDimensional K (raw U p) :=
  Submodule.finiteDimensional_of_le (raw_sub sub inc)

theorem into_raw (w : Fin 3 → P) :
    (combine U (fun i => p (w i))).range ≤ raw U p := by
  rintro _ ⟨x,rfl⟩
  rw [combine_val]
  apply Submodule.sum_mem
  intro i _
  exact (le_iSup (fun v => U.map (times (p v))) (w i)) ⟨_,(x i).property,rfl⟩

theorem kill_raw {D : P →ₗ[K] V K} {ℓ : Dual K K[X]} (inc : U ≤ H K 7) (ker : U ≤ L.ker)
    (hℓ : ∀ x g, g ∈ H K 7 → ℓ (p x*g) = D x ⬝ᵥ L g) :
    raw U p ≤ ℓ.ker := by
  apply iSup_le
  rintro x _ ⟨g,hg,rfl⟩
  change ℓ (p x*g) = 0
  rw [hℓ x g (inc hg),LinearMap.mem_ker.mp (ker hg),dotProduct_zero]

theorem score (sub : ∀ x, p x ∈ H K 3) {u v : P} (cop : Coprime (p u) (p v))
    (fits : ∀ D ∈ E, Fits p L D) (inc : U ≤ H K 7) (ker : U ≤ L.ker) :
    finrank K (raw U p) + finrank K (visible L E).range ≤ 11 := by
  let W := (raw U p).comap (H K 10).subtype
  have eq : W.map (H K 10).subtype = raw U p := by
    rw [Submodule.map_comap_eq,Submodule.range_subtype,inf_eq_right.mpr (raw_sub sub inc)]
  have d := Subspace.finrank_add_finrank_dualAnnihilator_eq W
  rw [Forms.dim] at d
  have low : (visible L E).range ≤ W.dualAnnihilator.map (lifted sub) := by
    rintro _ ⟨D,rfl⟩
    obtain ⟨ℓ,hℓ⟩ := readout sub cop (fits D.val D.property)
    refine ⟨ℓ.domRestrict (H K 10),?_,?_⟩
    · exact (Submodule.mem_dualAnnihilator _).mpr (fun x hx => kill_raw inc ker hℓ hx)
    funext x y
    exact (hℓ x y.val y.property).trans (visible_val D x y).symm
  have hi := (Submodule.finrank_mono low).trans (Submodule.finrank_map_le _ _)
  rw [← eq,Submodule.finrank_map_subtype_eq]

  exact (Nat.add_le_add_left hi _).trans_eq d

theorem vanish (sub : ∀ x, p x ∈ H K 3) {u v : P} (cop : Coprime (p u) (p v))
    (fits : ∀ D ∈ E, Fits p L D) (inc : U ≤ H K 7) (ker : U ≤ L.ker)
    (x : P) (closed : ∀ y ∈ H K 7, p x*y ∈ raw U p) (D) (hd : D ∈ E) :
    ∀ y ∈ (H K 7).map L, D x ⬝ᵥ y = 0 := by
  rintro _ ⟨y,hy,rfl⟩
  obtain ⟨ℓ,hℓ⟩ := readout sub cop (fits _ hd)
  rw [← hℓ x y hy]
  exact kill_raw inc ker hℓ (closed y hy)


end
end Length39.Small.Pin
#print axioms Length39.Small.Pin.score
