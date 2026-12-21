module

public import FitGap40

@[expose] public section

/-! On an incidence-free plane the defect never vanishes.
Taking ratios of its readings therefore gives functions regular
on every normalized patch. -/
namespace Length39.DoubleColumn
open Matrix Module MMRank Projection44 Rank38 Square39 Moving39 Rank344 Five39 High39
open High39.Last
noncomputable section
variable {K I : Type*} [Field K] [Fintype I]
variable {a : Square K I} {η θ : V K} {S : Set (V K)} {n : ℕ} {y : I → K}

open Length39.Charts
variable {U : Submodule K (V K)}

structure Free (a : Square K I) (η : V K) (U : Submodule K (V K)) : Prop where
  out : ∀ θ ∈ U, θ ≠ 0 → θ ∉ Submodule.span K {η}
  avoid : ∀ θ ∈ U, θ ≠ 0 → ∀ y, ¬ Incidence a η θ y

namespace Gap
variable (G : Gap a η) (A : Scene a η) (D : Free a η U)

include A D in
theorem live_defect {z : fullZ a η} (hz : z ∈ (contract a η θ).ker)
    (mem : θ ∈ U) (tn : θ ≠ 0) (zn : z ≠ 0) :
    G.ℓ θ z.val ≠ 0 := fun e =>
  D.avoid _ mem tn _ (G.incidence A hz (D.out _ mem tn) zn e)

theorem row_scale (θ : V K) (y : I → K) (v : V K) (c e : K) :
    G.ℓ (c • θ) (e • y) v = c * e * G.ℓ θ y v := by
  change G.σ (columnWords a (c • θ) v * (e • y)) = c * e * G.σ (columnWords a θ v * y)
  rw [map_smul,LinearMap.smul_apply,smul_mul_assoc,mul_smul_comm,map_smul,
    map_smul,smul_eq_mul,smul_eq_mul,mul_assoc]

theorem row_spec {X : Type*} {R : Subalgebra K (X → K)} {φ : R →ₐ[K] K}
    {u : X → V K} {w : X → I → K} (hu : Spec φ u θ) (hw : Spec φ w y) (v : V K) :
    Pass φ (fun x => G.ℓ (u x) (w x) v) (G.ℓ θ y v) :=
  ((hu.map ((columnWords a).flip v)).bilin hw (LinearMap.mul K _)) G.σ

theorem limit {X : Type*} {R : Subalgebra K (X → K)} {φ : R →ₐ[K] K}
    {u : X → V K} {w : X → fullZ a η} (hu : Spec φ u θ)
    (hw : Spec φ (fun x => (w x).val) y)
    (all : ∀ x, w x ∈ (contract a η (u x)).ker) :
    ∃ z : fullZ a η, z.val = y ∧ z ∈ (contract a η θ).ker := by
  have mem := spec_mem (fullZ a η) hw (fun x => (w x).property)
  let z : fullZ a η := ⟨y,mem⟩
  let L := (fullZ a η).subtype.leftInverse
  have eq (s : fullZ a η) : L s.val = s :=
    LinearMap.leftInverse_apply_of_inj (fullZ a η).ker_subtype s
  have hz : Spec φ w z := by
    have e : L y = z := eq z
    have h := hw.map L
    simp only [eq,e] at h
    exact h
  exact ⟨z,rfl,LinearMap.mem_ker.mpr ((hu.bilin hz (contractions a η)).zero
    (fun x => LinearMap.mem_ker.mp (all x)))⟩

include A D in
theorem finite_ratio [IsAlgClosed K] {X : Type*} (u : X → V K) (w : X → fullZ a η)
    (inside : ∀ x, u x ∈ U) (un : ∀ x, u x ≠ 0) (wn : ∀ x, w x ≠ 0)
    (zero : ∀ x, w x ∈ (contract a η (u x)).ker)
    (F : V K →ₗ[K] Dual K (V K)) (r : X → K)
    (eq : ∀ x v, F (u x) v = G.ℓ (u x) (w x).val v * r x) (i : I) :
    (Set.range fun x => (w x).val i * r x).Finite := by
  let y := fun x => (w x).val
  apply finite_product u y un (fun x e => wn x (Subtype.ext e))
  intro t S ψ θ tn ht b bn hb
  let X' := PairPatch u y t
  let c (x : X') := (u x.val t.1)⁻¹
  let e (x : X') := (y x.val t.2)⁻¹
  let s (x : X') := e x • w x.val
  have hmem : θ ∈ U := spec_mem U ht (fun x => U.smul_mem _ (inside x.val))
  have ker (x : X') : s x ∈ (contract a η (left u y t x)).ker := by
    change contractions a η (c x • u x.val) (e x • w x.val) = 0
    have z : contractions a η (u x.val) (w x.val) = 0 := zero x.val
    rw [map_smul,map_smul,LinearMap.smul_apply,z,smul_zero,smul_zero]
  obtain ⟨z,rfl,hz⟩ := limit (w:=s) ht hb ker
  have nz := G.live_defect A D hz hmem tn (fun h => bn (congrArg Subtype.val h))
  obtain ⟨v,hv⟩ := DFunLike.ne_iff.mp nz
  obtain ⟨d,hd,value⟩ := G.row_spec ht hb v
  refine ⟨d,fun h => hv (value.symm.trans h),?_⟩
  have num := ((ht (F.flip v)).mul (hb (LinearMap.proj i))).mem
  have good : d.val * (fun x => (w x.val).val i * r x.val) =
      (fun x : X' => F (left u y t x) v * right u y t x i) := by
    funext x
    rw [Pi.mul_apply,hd]
    change G.ℓ (c x • u x.val) (e x • y x.val) v * (y x.val i * r x.val) =
      F (c x • u x.val) v * (e x * y x.val i)
    rw [G.row_scale,map_smul,LinearMap.smul_apply,smul_eq_mul,eq]
    change c x * e x * G.ℓ (u x.val) (y x.val) v * (y x.val i * r x.val) =
      c x * (G.ℓ (u x.val) (y x.val) v * r x.val) * (e x * y x.val i)
    ring
  rw [good]
  exact num

end Gap

end
end Length39.DoubleColumn

#print axioms Length39.DoubleColumn.Gap.finite_ratio
