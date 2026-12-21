module

public import Mathlib.RingTheory.Etale.Kaehler
public import Mathlib.RingTheory.Etale.Field
public import Mathlib.RingTheory.Kaehler.Polynomial
public import Mathlib.RingTheory.AlgebraicIndependent.RankAndCardinality
public import Mathlib.LinearAlgebra.TensorProduct.Basis

@[expose] public section

/-!
# Choosing differential parameters

In an uncountable field of characteristic zero, avoiding finitely many algebraic
equations leaves arbitrarily many independent differential coordinates. We use
the Kähler differentials of a purely transcendental extension and the étale
base change isomorphism. The final statement needs only openness on each line.
-/

namespace Length39.Three
open Cardinal Module KaehlerDifferential
open scoped IntermediateField.algebraAdjoinAdjoin
noncomputable section
universe u
variable {K : Type u} [Field K] [CharZero K]

/-- Differentiate a transcendence basis over the prime field. -/
theorem differential_basis {ι : Type u} (x : ι → K) (b : IsTranscendenceBasis ℚ x) :
    ∃ B : Basis ι K Ω[K⁄ℚ], ∀ i, B i = D ℚ K (x i) := by
  let A := MvPolynomial ι ℚ
  let R := Algebra.adjoin ℚ (Set.range x)
  let F := IntermediateField.adjoin ℚ (Set.range x)
  let e : A ≃ₐ[ℚ] R := b.1.aevalEquiv
  let : Algebra A F := ((algebraMap R F).comp e.toRingEquiv.toRingHom).toAlgebra
  let : Algebra A K := ((algebraMap F K).comp (algebraMap A F)).toAlgebra
  let : IsScalarTower A F K := IsScalarTower.of_algebraMap_eq' rfl
  let : IsScalarTower ℚ A K := IsScalarTower.of_algebraMap_eq fun r => by
    change algebraMap ℚ K r = algebraMap R K (e (algebraMap ℚ A r))
    rw [e.commutes, ← IsScalarTower.algebraMap_apply]
  let : IsFractionRing A F := IsFractionRing.of_ringEquiv_left e.toRingEquiv (fun _ => rfl)
  let : Algebra.FormallyEtale A F := .of_isLocalization (nonZeroDivisors A)
  let : Algebra.IsAlgebraic F K := b.isAlgebraic_field
  let : Algebra.FormallyEtale F K := .of_isSeparable F K
  let : Algebra.FormallyEtale A K := .comp A F K
  let E := tensorKaehlerEquivOfFormallyEtale ℚ A K
  refine ⟨((mvPolynomialBasis ℚ ι).baseChange K).map E, ?_⟩
  intro i
  have h : algebraMap A K (MvPolynomial.X i) = x i := by
    change algebraMap R K (b.1.aevalEquiv (MvPolynomial.X i)) = _
    rw [b.1.algebraMap_aevalEquiv, MvPolynomial.aeval_X]
  rw [Basis.map_apply, Basis.baseChange_apply, mvPolynomialBasis_apply,
    ← h, ← tensorKaehlerEquivOfFormallyEtale_symm_D_algebraMap ℚ A K]
  exact E.apply_symm_apply _

theorem infinite_basis [Uncountable K] {ι : Type u} (x : ι → K)
    (b : IsTranscendenceBasis ℚ x) : Infinite ι := by
  by_contra! finite
  let : Finite ι := finite
  let R := Algebra.adjoin ℚ (Set.range x)
  let : Algebra.IsAlgebraic R K := b.isAlgebraic
  let : Countable ℚ := Function.Injective.countable
    (f := fun x : ℚ => (x.num,x.den)) (by
      intro x y e
      exact Rat.ext (congrArg Prod.fst e) (congrArg Prod.snd e))
  let : Countable (MvPolynomial ι ℚ) := by
    apply mk_le_aleph0_iff.mp
    apply MvPolynomial.cardinalMk_le_max_lift.trans
    apply sup_le _ le_rfl
    apply sup_le
    · simp
    · simp
  let : Countable R := Countable.of_equiv (MvPolynomial ι ℚ) b.1.aevalEquiv.toEquiv
  have h := Algebra.IsAlgebraic.cardinalMk_le_max R K
  exact (not_le.mpr (aleph0_lt_mk (α:=K))) (h.trans (max_le (mk_le_aleph0 (α:=R)) le_rfl))

/-- Parameters with freely prescribable derivatives relative to a fixed set of constants. -/
def FreeOver {ι : Type*} (C : Set K) (v : ι → K) : Prop :=
  ∀ w : ι → K, ∃ δ : Derivation ℚ K K, (∀ c ∈ C, δ c = 0) ∧ ∀ i, δ (v i) = w i

theorem free_open [Uncountable K] {ι : Type*} [Finite ι]
    (C : Set K) (hc : C.Finite) (W : Set (ι → K))
    (op : ∀ x ∈ W, ∀ y, Set.Finite {t : K | x + t • y ∉ W}) (ne : W.Nonempty) :
    ∃ v ∈ W, FreeOver C v := by
  classical
  obtain ⟨κ,x,h⟩ := exists_isTranscendenceBasis' ℚ K
  let := infinite_basis x h
  obtain ⟨B,hB⟩ := differential_basis x h
  obtain ⟨u,hu⟩ := ne
  let bad := ⋃ c ∈ C ∪ Set.range u, ((B.repr (D ℚ K c)).support : Set κ)
  have fin : bad.Finite :=
    (hc.union (Set.finite_range u)).biUnion (fun _ _ => Finset.finite_toSet _)
  have inf : (badᶜ).Infinite := fin.infinite_compl
  let := Fintype.ofFinite ι
  let g : ι ↪ ℕ := (Fintype.equivFin ι).toEmbedding.trans ⟨Fin.val, Fin.val_injective⟩
  let j : ι ↪ κ := (g.trans inf.natEmbedding).trans (Function.Embedding.subtype _)
  have good (i : ι) (c : K) (m : c ∈ C ∪ Set.range u) :
      B.repr (D ℚ K c) (j i) = 0 := by
    rw [← Finsupp.notMem_support_iff]
    intro hc'
    have outside : j i ∉ bad := (Set.Infinite.natEmbedding _ inf (g i)).property
    exact outside (Set.mem_iUnion₂.mpr ⟨c,m,hc'⟩)
  let y (i : ι) := x (j i)
  obtain ⟨n,hn⟩ := (((op u hu y).insert 0).preimage (Nat.cast_injective (R:=K)).injOn).exists_notMem
  change (n : K) ∉ insert 0 {t : K | u + t • y ∉ W} at hn
  have hn0 : (n : K) ≠ 0 := fun eq => hn (Or.inl eq)
  refine ⟨u + (n : K) • y, by by_contra hne; exact hn (Or.inr hne), ?_⟩
  intro w
  let δ (i : ι) : Derivation ℚ K K := (B.coord (j i)).compDer (D ℚ K)
  have van (i : ι) (c : K) (m : c ∈ C ∪ Set.range u) : δ i c = 0 := good i c m
  have val (i k : ι) : δ i (y k) = if k = i then 1 else 0 := by
    change B.coord (j i) (D ℚ K (x (j k))) = _
    rw [← hB]
    simp [Basis.coord_apply, Finsupp.single_apply, j.injective.eq_iff]
  have appl (c : K) : (∑ i, (w i / (n : K)) • δ i) c =
      ∑ i, (w i / (n : K)) * δ i c := by
    change (Derivation.coeFnAddMonoidHom (∑ i, (w i / (n : K)) • δ i)) c = _
    rw [map_sum, Finset.sum_apply]
    rfl
  refine ⟨∑ i, (w i / (n : K)) • δ i,?_,?_⟩
  · intro c hm
    simp [appl, fun i => van i c (Or.inl hm)]
  intro k
  have hv : ∀ i, δ i (u k) = 0 := fun i => van i _ (Or.inr ⟨k,rfl⟩)
  simp [appl, hv, Derivation.leibniz, val, hn0, mul_ite]

theorem FreeOver.pair {ι κ : Type*} {C : Set K} {x : ι → K} {y : κ → K}
    (hx : FreeOver C x) (hy : FreeOver (C ∪ Set.range x) y)
    (v : ι → K) (w : κ → K) : ∃ δ : Derivation ℚ K K,
      (∀ c ∈ C, δ c = 0) ∧ (∀ i, δ (x i) = v i) ∧ ∀ j, δ (y j) = w j := by
  obtain ⟨d,hd,dx⟩ := hx v
  obtain ⟨e,he,ey⟩ := hy (fun j => w j - d (y j))
  refine ⟨d + e, ?_, ?_, ?_⟩
  · intro c hc
    simp [hd c hc, he c (Or.inl hc)]
  · intro i
    simp [dx, he _ (Or.inr ⟨i,rfl⟩)]
  · intro j
    simp [ey]

end
end Length39.Three

#print axioms Length39.Three.free_open
