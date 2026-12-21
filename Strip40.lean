module

public import ConstantSix39

@[expose] public section

/-! A four-dimensional space of row directions. Under the uniform
bound of three on the kernels, a space of matrices meeting every
rank-one column direction is a single four-dimensional strip. -/
namespace Length39.Small
open Matrix Module MMRank Projection44 Rank38 Square39 Moving39 Rank344 Five39 High39
noncomputable section
variable {K : Type*} [Field K]
variable (H : Submodule K (M4 K))

def rowCap : Prop :=
  ∀ u : V K, u ≠ 0 → finrank K ((Full.rowEval u).domRestrict H).ker ≤ 3

theorem exhausted (cap : rowCap H) {u : V K} (hu : u ≠ 0)
    (W : V K →ₗ[K] M4 K) (hi : Function.Injective W)
    (hm : ∀ x, W x ∈ H)
    (hz : ∀ x, u ⬝ᵥ x = 0 → u ᵥ* W x = 0)
    {C : M4 K} (hc : C ∈ H) (he : u ᵥ* C = 0) :
    ∃ x, W x = C := by
  let U := coordinateHyperplane u
  let G := W.comp U.subtype
  let E := ((Full.rowEval u).domRestrict H).ker
  have le : G.range ≤ E.map H.subtype := by
    rintro _ ⟨x,rfl⟩
    exact ⟨⟨W x.val,hm _⟩,hz _ x.property,rfl⟩
  have inj : Function.Injective G := hi.comp U.subtype_injective
  have eq : G.range = E.map H.subtype := by
    apply Submodule.eq_of_le_of_finrank_le le
    rw [Submodule.finrank_map_subtype_eq,LinearMap.finrank_range_of_inj inj]
    have low : finrank K U + 1 = 4 := finrank_coordinateHyperplane_add_one _ hu
    have high : finrank K E ≤ 3 := cap _ hu
    omega
  have cm : C ∈ E.map H.subtype := ⟨⟨C,hc⟩,he,rfl⟩
  obtain ⟨x,hx⟩ := LinearMap.mem_range.mp (eq.ge cm)
  exact ⟨x.val,hx⟩

abbrev axis (K : Type*) [Field K] (i : Fin 4) : V K := Pi.single i 1

def assembled (s : Fin 4 → V K) : V K →ₗ[K] M4 K where
  toFun x := Matrix.of fun i j => x i * s i j
  map_add' := by
    intro x y
    ext i j
    exact add_mul (x i) (y i) (s i j)
  map_smul' := by
    intro c x
    ext i j
    exact mul_assoc c (x i) (s i j)

theorem assembled_mem (s : Fin 4 → V K)
    (hs : ∀ i, vecMulVec (axis K i) (s i) ∈ H) (x : V K) :
    assembled s x ∈ H := by
  have e : assembled s x = ∑ i, x i • vecMulVec (axis K i) (s i) := by
    ext j k
    simp [assembled,Matrix.sum_apply,axis,vecMulVec_apply,Pi.single_apply,ite_mul,mul_ite]
  rw [e]
  exact Submodule.sum_mem _ (fun i _ => H.smul_mem _ (hs i))

theorem assembled_inj (s : Fin 4 → V K) (hn : ∀ i, s i ≠ 0) :
    Function.Injective (assembled s) := by
  intro x y e
  funext i
  obtain ⟨j,hj⟩ := Function.ne_iff.mp (hn i)
  apply mul_right_cancel₀ (show s i j ≠ 0 from hj)
  exact congrArg (fun A : M4 K => A i j) e

theorem axis_ne (i : Fin 4) : axis K i ≠ 0 := by
  intro h
  have := congrFun h i
  simp [axis] at this

theorem assembled_row (s : Fin 4 → V K) (x : V K) (i : Fin 4) :
    axis K i ᵥ* assembled s x = x i • s i := by
  rw [axis,single_vecMul,one_smul]
  rfl

theorem whole_strip (cap : rowCap H)
    (bad : ∀ f : V K, ∃ u : V K, u ≠ 0 ∧ vecMulVec f u ∈ H) :
    ∃ u : V K, u ≠ 0 ∧ ∀ f, vecMulVec f u ∈ H := by
  classical
  choose s hn hm using fun i : Fin 4 => bad (axis K i)
  suffices h : ∀ i, vecMulVec (axis K i) (s 0) ∈ H by
    exact ⟨s 0,hn _,fun f => assembled_mem H (fun _ => s 0) h f⟩
  intro i
  by_cases i0 : i = 0
  · subst i
    exact hm _
  obtain ⟨k,hk,kn⟩ := (show ∀ j : Fin 4, ∃ k : Fin 4, k ≠ j ∧ k ≠ 0 by decide) i
  let f := axis K i + axis K 0
  obtain ⟨u,un,hu⟩ := bad f
  have dot (r : Fin 4) (v : V K) : axis K r ⬝ᵥ v = v r := by simp [axis]
  have he : axis K k ᵥ* vecMulVec f u = 0 := by
    rw [vecMul_vecMulVec,dot]
    simp [f,axis,hk,kn]
  have h0 (x : V K) (hx : axis K k ⬝ᵥ x = 0) :
      axis K k ᵥ* assembled s x = 0 := by
    rw [assembled_row,← dot k x,hx,zero_smul]
  obtain ⟨x,eq⟩ := exhausted H cap (axis_ne k) (assembled s)
    (assembled_inj s hn) (assembled_mem H s hm) h0 hu he
  have val (r : Fin 4) (hr : f r = 1) : x r • s r = u := by
    rw [← assembled_row,eq,vecMul_vecMulVec,dot,hr,one_smul]
  have a := val i (by simp [f,axis,i0])
  have b := val 0 (by simp [f,axis,Ne.symm i0])
  have nz : x 0 ≠ 0 := by rintro e; rw [e,zero_smul] at b; exact un b.symm
  apply (Submodule.smul_mem_iff _ nz).mp
  rw [← vecMulVec_smul,b,← a,vecMulVec_smul]
  exact H.smul_mem _ (hm i)

end
end Length39.Small
#print axioms Length39.Small.whole_strip
