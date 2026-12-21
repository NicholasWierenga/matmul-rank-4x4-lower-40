module

public import Rank38

@[expose] public section

/-! A common eight-dimensional subcode of two generalized
Reed–Solomon codes contains enough pairs differing by monomials. -/
namespace Rank39
open Polynomial Module
noncomputable section
variable {K I : Type*} [Field K] [Fintype I]


omit [Fintype I] in
theorem polynomial_dim (n : ℕ) : finrank K (degreeLT K n) = n :=
  (degreeLTEquiv K n).finrank_eq.trans (by simp)

omit [Fintype I] in
theorem polynomial_lt {p : K[X]} {n : ℕ} (hn : 0 < n) (hp : p ∈ degreeLT K n) :
    p.natDegree < n := by
  by_cases h : p = 0
  · rwa [h,natDegree_zero]
  exact (natDegree_lt_iff_degree_lt h).mpr (mem_degreeLT.mp hp)

omit [Fintype I] in
theorem polynomial_mem {p : K[X]} {n : ℕ} (hp : p.natDegree < n) :
    p ∈ degreeLT K n := by
  by_cases h : p = 0
  · rw [h]; exact Submodule.zero_mem _
  exact mem_degreeLT.mpr ((natDegree_lt_iff_degree_lt h).mp hp)

omit [Fintype I] in
theorem triple_constraints {V P : Type*} [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] [AddCommGroup P] [Module K P] [FiniteDimensional K P]
    {ι : Type*} [Fintype ι] (L : Submodule K V) (a b : P →ₗ[K] V) (c : P →ₗ[K] ι → K)
    (dim : 2 * (finrank K V - finrank K L) + Fintype.card ι < finrank K P) :
    ∃ p : P, p ≠ 0 ∧ a p ∈ L ∧ b p ∈ L ∧ c p = 0 := by
  let T := (L.mkQ.comp a).prod ((L.mkQ.comp b).prod c)
  have hn : T.ker ≠ ⊥ := by
    apply LinearMap.ker_ne_bot_of_finrank_lt
    rw [Module.finrank_prod,Module.finrank_prod,Module.finrank_fintype_fun_eq_card,
      Submodule.finrank_quotient]
    omega
  obtain ⟨p,hp,hp0⟩ := T.ker.ne_bot_iff.mp hn
  have e := LinearMap.mem_ker.mp hp
  exact ⟨p,hp0,(Submodule.Quotient.mk_eq_zero L).mp (congrArg Prod.fst e),
    (Submodule.Quotient.mk_eq_zero L).mp (congrArg Prod.fst (congrArg Prod.snd e)),
    congrArg Prod.snd (congrArg Prod.snd e)⟩

def sample (x : K) : K[X] →ₗ[K] K where
  toFun p := p.eval x
  map_add' := by intro p q; exact eval_add
  map_smul' := by intro c p; simp

instance poly_finite {n : ℕ} : FiniteDimensional K (degreeLT K n) :=
  Module.Finite.equiv (degreeLTEquiv K n).symm

omit [Fintype I] in
theorem restricted_pair {A : Type*} [AddCommGroup A] [Module K A]
    (V P H : Submodule K A) [FiniteDimensional K V] [FiniteDimensional K P]
    (f : A →ₗ[K] A) {ι : Type*} [Fintype ι] (v : ι → A →ₗ[K] K)
    (sub : H ≤ V) (subP : P ≤ V) (into : ∀ p ∈ P, f p ∈ V)
    (dim : 2 * (finrank K V - finrank K H) + Fintype.card ι < finrank K P) :
    ∃ p ∈ H, p ≠ 0 ∧ f p ∈ H ∧ ∀ i, v i p = 0 := by
  let L := H.comap V.subtype
  have eq : L.map V.subtype = H := by
    ext p
    constructor
    · rintro ⟨q,hq,rfl⟩
      exact hq
    · intro hp
      exact ⟨⟨p,sub hp⟩,hp,rfl⟩
  have e : finrank K L = finrank K H := by
    rw [← Submodule.finrank_map_subtype_eq V L,eq]
  let a := P.subtype.codRestrict V fun p => subP p.property
  let b := (f.comp P.subtype).codRestrict V fun p => into _ p.property
  let c := LinearMap.pi fun i => (v i).comp P.subtype
  obtain ⟨p,hp,h1,h2,h3⟩ := triple_constraints L a b c (by rwa [e])
  exact ⟨p.val,h1,fun h => hp (Subtype.ext h),h2,fun i => congrFun h3 i⟩

omit [Fintype I] in
theorem pair_on (H : Submodule K K[X]) (sub : H ≤ degreeLT K 12) (hd : 8 ≤ finrank K H)
    (j : ℕ) (hj : j ≤ 3) {ι : Type*} [Fintype ι]
    (v : ι → K) (hc : Fintype.card ι + j ≤ 3) :
    ∃ p ∈ H, p ≠ 0 ∧ X^j * p ∈ H ∧ ∀ i, p.eval (v i) = 0 := by
  refine restricted_pair (degreeLT K 12) (degreeLT K (12-j)) H (LinearMap.mulLeft K (X^j))
    (fun i => sample (v i)) sub ?_ ?_ ?_
  · intro p hp
    have h := polynomial_lt (by omega) hp
    exact polynomial_mem (by omega : p.natDegree < 12)
  · intro p hp
    have h := polynomial_lt (by omega) hp
    apply polynomial_mem
    change (X^j * p).natDegree < 12
    exact lt_of_le_of_lt natDegree_mul_le (by rw [natDegree_X_pow]; omega)
  · rw [polynomial_dim,polynomial_dim]
    omega

end
end Rank39
