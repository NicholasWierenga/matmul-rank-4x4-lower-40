module

public import PlaneColumns40

@[expose] public section

/-! A pair of linear families has constant kernel dimensions
on a common nonempty open set. Apply this to the packed
conductor equations and to their extension by the column readings. -/
namespace Length39.Small
open Matrix Module MMRank Projection44 Rank38 Square39 Moving39 High39 High39.Last
noncomputable section
open scoped Classical
variable {K I : Type*} [Field K] [Fintype I]
variable {a : Square K I} {η : V K} {J : Chart K}

namespace PairLift

section
variable {U X Y Z : Type*} [AddCommGroup U] [Module K U]
  [AddCommGroup X] [Module K X] [FiniteDimensional K X]
  [AddCommGroup Y] [Module K Y] [AddCommGroup Z] [Module K Z]

theorem fixed (A : U →ₗ[K] X →ₗ[K] Y) (B : U →ₗ[K] X →ₗ[K] Z) :
    ∃ T : Set U, OpenLine K T ∧ T.Nonempty ∧ ∀ p ∈ T, ∀ q ∈ T,
      finrank K ((A p).ker.map (B p)) = finrank K ((A q).ker.map (B q)) := by
  let D : U →ₗ[K] X →ₗ[K] Y × Z :=
    { toFun p := (A p).prod (B p)
      map_add' := by intros;rw [map_add,map_add];rfl
      map_smul' := by intros;rw [map_smul,map_smul];rfl }
  have ex : ∃ n, ∃ p, finrank K (A p).ker + finrank K (D p).ker = n := ⟨_,0,rfl⟩
  obtain ⟨r,hr⟩ := Nat.find_spec ex
  let T := {p | finrank K (A p).ker ≤ finrank K (A r).ker} ∩
    {p | finrank K (D p).ker ≤ finrank K (D r).ker}
  have value (p : U) (hp : p ∈ T) :
      finrank K ((A p).ker.map (B p)) = finrank K ((A r).ker.map (B r)) := by
    have lo := Nat.find_min' ex
      (m:=finrank K (A p).ker + finrank K (D p).ker) ⟨p,rfl⟩
    have a : finrank K (A p).ker ≤ finrank K (A r).ker := hp.1
    have d : finrank K (D p).ker ≤ finrank K (D r).ker := hp.2
    have eq (x : U) : (A x).ker ⊓ (B x).ker = (D x).ker :=
      (LinearMap.ker_prod (A x) (B x)).symm
    have h := count_kernel (B p) (A p).ker
    have k := count_kernel (B r) (A r).ker
    rw [eq] at h k
    omega
  exact ⟨T,(kernel_open A _).inter (kernel_open D _),⟨r,le_refl (finrank K (A r).ker),le_refl (finrank K (D r).ker)⟩,
    fun p hp q hq => (value p hp).trans (value q hq).symm⟩

omit [FiniteDimensional K X] in
def both (J : Chart K) (A : V K →ₗ[K] X →ₗ[K] Y) :
    (P3 K × P3 K) →ₗ[K] X →ₗ[K] Y × Y where
  toFun p := (A (p.1 ᵥ* J)).prod (A (p.2 ᵥ* J))
  map_add' := by
    intro p q
    rw [Prod.fst_add,Prod.snd_add,add_vecMul,add_vecMul,map_add,map_add]
    rfl
  map_smul' := by
    intro k p
    rw [Prod.smul_fst,Prod.smul_snd,smul_vecMul,smul_vecMul,map_smul,map_smul]
    rfl
end

end PairLift
end
end Length39.Small

#print axioms Length39.Small.PairLift.fixed

namespace Length39.Small
open Matrix Module MMRank Projection44 Rank38 Square39 Moving39 High39 High39.Last
noncomputable section
open scoped Classical
variable {K I : Type*} [Field K] [Fintype I]
variable {a : Square K I} {η : V K} {J : Chart K}

namespace PairLift


def tests (a : Square K I) (η : V K) :
    V K →ₗ[K] Single.Pack K I →ₗ[K] Fin 4 → QuotB a η where
  toFun x :=
    { toFun := fun t i => (B0 a η).mkQ (words a η x * t i)
      map_add' := by
        intro s t
        funext i
        simp only [Pi.add_apply,mul_add,map_add]
      map_smul' := by
        intro k t
        funext i
        simp only [Pi.smul_apply,mul_smul_comm,map_smul,RingHom.id_apply] }
  map_add' := by
    intro x y
    apply LinearMap.ext
    intro t
    funext i
    change (B0 a η).mkQ (words a η (x+y) * t i) = _ + _
    rw [map_add,add_mul,map_add]
    rfl
  map_smul' := by
    intro k x
    apply LinearMap.ext
    intro t
    funext i
    change (B0 a η).mkQ (words a η (k • x) * t i) = k • _
    rw [map_smul,smul_mul_assoc,map_smul]
    rfl

theorem vanishes (x : V K) (t : Single.Pack K I) :
    tests a η x t = 0 ↔ ∀ i, words a η x * t i ∈ B0 a η := by
  rw [funext_iff]
  exact forall_congr' (fun i => Submodule.Quotient.mk_eq_zero _)

theorem packed (x : V K) (z : I → K) (y : V K) :
    Single.gather a η (fun i => y i • z) x = block a η z x *ᵥ y := by
  change (∑ i, High39.Last.column a η (y i • z) (Pi.single i 1)) x = _
  rw [LinearMap.sum_apply]
  funext j
  simp only [Finset.sum_apply,High39.Last.column,LinearMap.comp_apply,map_smul,LinearMap.smul_apply]
  change (∑ i, (y i • (block a η z x *ᵥ Pi.single i 1)) j) = _
  simp [Matrix.mulVec,dotProduct,mul_comm]

theorem recover (a : Square K I) (η x y : V K) :
    ((tests a η x).prod (tests a η y)).ker.map
      (((Single.gather a η).flip x).prod ((Single.gather a η).flip y)) =
        planeColumns a η x y := by
  apply le_antisymm
  · rintro _ ⟨t,ht,rfl⟩
    rw [LinearMap.ker_prod] at ht
    have hx := (vanishes _ _).mp (LinearMap.mem_ker.mp ht.1)
    have hy := (vanishes _ _).mp (LinearMap.mem_ker.mp ht.2)
    let F := fun i => High39.Last.column a η (t i) (Pi.single i 1)
    change ((∑ i, F i) x, (∑ i, F i) y) ∈ planeColumns a η x y
    have e : ((∑ i, F i) x, (∑ i, F i) y) = ∑ i, (F i x,F i y) := by
      let M := (LinearMap.applyₗ (R:=K) (M₂:=V K) x).prod
        (LinearMap.applyₗ (R:=K) (M₂:=V K) y)
      exact map_sum M F Finset.univ
    rw [e]
    exact Submodule.sum_mem _ fun i _ => Submodule.subset_span ⟨t i,hx i,hy i,Pi.single i 1,rfl⟩
  apply Submodule.span_le.mpr
  rintro _ ⟨z,hx,hy,w,rfl⟩
  refine ⟨fun i => w i • z,?_,?_⟩
  · rw [LinearMap.ker_prod]
    constructor
    · apply (vanishes _ _).mpr
      intro i
      rw [mul_smul_comm]
      exact (B0 a η).smul_mem _ hx
    · apply (vanishes _ _).mpr
      intro i
      rw [mul_smul_comm]
      exact (B0 a η).smul_mem _ hy
  exact Prod.ext (packed x z w) (packed y z w)

end PairLift
end
end Length39.Small

#print axioms Length39.Small.PairLift.recover

namespace Length39.Small
open Matrix Module MMRank Projection44 Rank38 Square39 Moving39 High39 High39.Last
noncomputable section
open scoped Classical
variable {K I : Type*} [Field K] [Fintype I]
variable {a : Square K I} {η : V K} {J : Chart K}

open PairLift


theorem plane_open
    (large : ∀ T : Set (P3 K × P3 K), OpenLine K T → T.Nonempty →
      ∃ p ∈ T, 3 ≤ finrank K (planeColumns a η (p.1 ᵥ* J) (p.2 ᵥ* J))) :
    ∃ U : Set (P3 K × P3 K), OpenLine K U ∧ U.Nonempty ∧
      ∀ p ∈ U, 3 ≤ finrank K (planeColumns a η (p.1 ᵥ* J) (p.2 ᵥ* J)) := by
  obtain ⟨T,op,ne,h⟩ := PairLift.fixed (both J (tests a η)) (both J (Single.gather a η).flip)
  obtain ⟨p,hp,hi⟩ := large T op ne
  refine ⟨T,op,ne,?_⟩
  intro q hq
  rw [← recover] at hi ⊢
  exact hi.trans (h p hp q hq).le

end
end Length39.Small
#print axioms Length39.Small.plane_open
