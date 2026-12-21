module

public import Ready

@[expose] public section

/-! A two-direction estimate with no puncturing loss. Use an auxiliary
full-support word t complementary to x and y. Pair the graph of the two
N-multiplications against the three-direction B-projection. -/
namespace Rank38
open MMRank Matrix Module Projection44
noncomputable section

variable {K I : Type*} [Field K] [Fintype I]

abbrev plane (x y : I → K) := Submodule.span K ({x,y} : Set (I → K))
abbrev triple (t x y : I → K) := Submodule.span K (Set.range ![t,x,y])

omit [Fintype I] in
theorem plane_mem (N : Submodule K (I → K)) (x y w : I → K) :
    w ∈ conductor N (plane x y) ↔ x*w ∈ N ∧ y*w ∈ N := by
  rw [mem_conductor]
  constructor
  · intro h
    exact ⟨h x (Submodule.subset_span (by simp)),h y (Submodule.subset_span (by simp))⟩
  · rintro ⟨hx,hy⟩ v hv
    have le : plane x y ≤ N.comap (LinearMap.mulRight K w) := by
      apply Submodule.span_le.mpr
      intro z hz
      rcases Set.mem_insert_iff.mp hz with rfl|he
      · exact hx
      · rw [Set.mem_singleton_iff.mp he]; exact hy
    exact le hv

omit [Fintype I] in
theorem triple_mem (N : Submodule K (I → K)) (t x y w : I → K) :
    w ∈ conductor N (triple t x y) ↔ t*w ∈ N ∧ x*w ∈ N ∧ y*w ∈ N := by
  rw [mem_conductor]
  constructor
  · intro h
    have g (i : Fin 3) := h _ (Submodule.subset_span (Set.mem_range_self i))
    exact ⟨g 0,g 1,g 2⟩
  · rintro ⟨ht,hx,hy⟩ v hv
    have le : triple t x y ≤ N.comap (LinearMap.mulRight K w) := by
      apply Submodule.span_le.mpr
      rintro _ ⟨i,rfl⟩
      fin_cases i
      · exact ht
      · exact hx
      · exact hy
    exact le hv

def leftBlock (N L : Submodule K (I → K)) (x y : I → K) :
    ((Fin 2 → N) × L) →ₗ[K] (Fin 2 × I → K) where
  toFun z ji := ![(z.1 0).val - x*z.2.val, (z.1 1).val - y*z.2.val] ji.1 ji.2
  map_add' := by intro z w; funext ⟨j,i⟩; fin_cases j <;> simp <;> ring
  map_smul' := by intro r z; funext ⟨j,i⟩; fin_cases j <;> simp <;> ring

def rightBlock (B : Submodule K (I → K)) (t x y : I → K) :
    (Fin 3 → B) →ₗ[K] (Fin 2 × I → K) where
  toFun b ji := ![t*(b 1).val - x*(b 0).val, t*(b 2).val - y*(b 0).val] ji.1 ji.2
  map_add' := by intro z w; funext ⟨j,i⟩; fin_cases j <;> simp <;> ring
  map_smul' := by intro r z; funext ⟨j,i⟩; fin_cases j <;> simp <;> ring

theorem left_kernel (N L : Submodule K (I → K)) (x y : I → K) :
    finrank K (leftBlock N L x y).ker ≤ finrank K (conductor N (plane x y)) := by
  let F := leftBlock N L x y
  let snd := (L.subtype.comp (LinearMap.snd K (Fin 2 → N) L)).comp F.ker.subtype
  have eq (z : F.ker) (j : Fin 2) :
      (z.val.1 j).val = ![x,y] j * snd z := by
    funext i
    have h := congrFun (LinearMap.mem_ker.mp z.property) (j,i)
    fin_cases j <;> exact sub_eq_zero.mp h
  have hi : Function.Injective snd := by
    intro z w he
    apply Subtype.ext
    apply Prod.ext
    · funext j
      apply Subtype.ext
      rw [eq z,eq w,he]
    · exact Subtype.ext he
  have sub : snd.range ≤ conductor N (plane x y) := by
    rintro _ ⟨z,rfl⟩
    have hv (j) : ![x,y] j * snd z ∈ N := by rw [← eq]; exact (z.val.1 j).property
    exact (plane_mem N x y _).mpr ⟨hv 0,hv 1⟩
  have h := Submodule.finrank_mono sub
  rwa [LinearMap.finrank_range_of_inj hi] at h

theorem right_kernel (B : Submodule K (I → K)) (t x y : I → K) (ht : ∀ i, t i ≠ 0) :
    finrank K (rightBlock B t x y).ker ≤ finrank K (conductor B (triple t x y)) := by
  let G := rightBlock B t x y
  let first := (B.subtype.comp (LinearMap.proj 0 : (Fin 3 → B) →ₗ[K] B)).comp G.ker.subtype
  let r := (LinearMap.mulLeft K (fun i => (t i)⁻¹)).comp first
  have hfirst (z : G.ker) : t * r z = (z.val 0).val := by
    funext i
    change t i * ((t i)⁻¹ * (z.val 0).val i) = _
    exact mul_inv_cancel_left₀ (ht i) _
  have eq (z : G.ker) (j : Fin 3) :
      (z.val j).val = ![t,x,y] j * r z := by
    funext i
    apply mul_left_cancel₀ (ht i)
    rw [← Pi.mul_apply t,← Pi.mul_apply t,mul_left_comm t _ (r z),hfirst]
    have h0 := congrFun (LinearMap.mem_ker.mp z.property) (0,i)
    have h1 := congrFun (LinearMap.mem_ker.mp z.property) (1,i)
    fin_cases j
    · rfl
    · exact sub_eq_zero.mp h0
    · exact sub_eq_zero.mp h1
  have inj : Function.Injective r := by
    intro z w he
    apply Subtype.ext
    funext j
    apply Subtype.ext
    rw [eq z,eq w,he]
  have sub : r.range ≤ conductor B (triple t x y) := by
    rintro _ ⟨z,rfl⟩
    have hv (j) : ![t,x,y] j * r z ∈ B := by rw [← eq]; exact (z.val j).property
    exact (triple_mem B t x y _).mpr ⟨hv 0,hv 1,hv 2⟩
  have h := Submodule.finrank_mono sub
  rwa [LinearMap.finrank_range_of_inj inj] at h

abbrev orthPlane (B : Submodule K (I → K)) (t x y : I → K) :=
  coordinateOrthogonal ((plane x y * B).map (LinearMap.mulLeft K t))

theorem blocks_orthogonal (N B : Submodule K (I → K)) (t x y : I → K)
    (ho : triple t x y * B ≤ coordinateOrthogonal N)
    (z : (Fin 2 → N) × orthPlane B t x y) (b : Fin 3 → B) :
    leftBlock N (orthPlane B t x y) x y z ⬝ᵥ symplecticRotation (rightBlock B t x y b) = 0 := by
  have all (j : Fin 2) (k l : Fin 3) :
      (z.1 j).val ⬝ᵥ (![t,x,y] k * (b l).val) = 0 :=
    Submodule.mem_orthogonalBilin.mp (ho (Submodule.mul_mem_mul
      (Submodule.subset_span (Set.mem_range_self k)) (b l).property)) _ (z.1 j).property
  have extra (u) (hu : u ∈ plane x y) (j : Fin 3) :
      (t * (u * (b j).val)) ⬝ᵥ z.2.val = 0 :=
    Submodule.mem_orthogonalBilin.mp z.2.property _
      ⟨_,Submodule.mul_mem_mul hu (b j).property,rfl⟩
  have ht := all 0 0 2
  have hy := all 0 2 0
  have hu := all 1 0 1
  have hx := all 1 1 0
  change (z.1 0).val ⬝ᵥ (t * (b 2).val) = 0 at ht
  change (z.1 0).val ⬝ᵥ (y * (b 0).val) = 0 at hy
  change (z.1 1).val ⬝ᵥ (t * (b 1).val) = 0 at hu
  change (z.1 1).val ⬝ᵥ (x * (b 0).val) = 0 at hx
  have ex := extra x (Submodule.subset_span (by simp)) 2
  have ey := extra y (Submodule.subset_span (by simp)) 1
  calc
    _ = (z.1 0).val ⬝ᵥ (t * (b 2).val) - (z.1 0).val ⬝ᵥ (y * (b 0).val)
        - (z.1 1).val ⬝ᵥ (t * (b 1).val) + (z.1 1).val ⬝ᵥ (x * (b 0).val)
        - (t * (x * (b 2).val)) ⬝ᵥ z.2.val + (t * (y * (b 1).val)) ⬝ᵥ z.2.val := by
      simp only [dotProduct,Fintype.sum_prod_type,Fin.sum_univ_two,leftBlock,rightBlock,
        symplecticRotation,LinearMap.coe_mk,AddHom.coe_mk,LinearEquiv.coe_mk,
        Matrix.cons_val_zero,Matrix.cons_val_one,Pi.sub_apply,Pi.mul_apply]
      simp only [← Finset.sum_add_distrib,← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro i _
      ring
    _ = _ := by rw [ht,hy,hu,hx,ex,ey]; ring

theorem two_direction (N B : Submodule K (I → K)) (t x y : I → K)
    (ht : ∀ i, t i ≠ 0) (ho : triple t x y * B ≤ coordinateOrthogonal N) :
    2 * finrank K N + 3 * finrank K B ≤ Fintype.card I +
      finrank K (plane x y * B) + finrank K (conductor N (plane x y)) +
      finrank K (conductor B (triple t x y)) := by
  let L := orthPlane B t x y
  let f := leftBlock N L x y
  let g := rightBlock B t x y
  have hor : g.range.map symplecticRotation.toLinearMap ≤ coordinateOrthogonal f.range := by
    rintro _ ⟨_,⟨b,rfl⟩,rfl⟩
    apply Submodule.mem_orthogonalBilin.mpr
    rintro _ ⟨z,rfl⟩
    exact blocks_orthogonal N B t x y ho z b
  have hb := Submodule.finrank_mono hor
  rw [LinearEquiv.finrank_map_eq,finrank_coordinateOrthogonal,Fintype.card_prod,
    Fintype.card_fin] at hb
  have hf := f.finrank_range_add_finrank_ker
  have hg := g.finrank_range_add_finrank_ker
  rw [Module.finrank_prod] at hf
  simp only [Module.finrank_pi_fintype,Finset.sum_const,Finset.card_univ,
    Fintype.card_fin,smul_eq_mul] at hf hg
  have cap := f.range.finrank_le
  rw [Module.finrank_fintype_fun_eq_card,Fintype.card_prod,Fintype.card_fin] at cap
  have hl : finrank K L + finrank K (plane x y * B) ≥ Fintype.card I := by
    unfold L orthPlane
    rw [finrank_coordinateOrthogonal]
    have le := Submodule.finrank_map_le (LinearMap.mulLeft K t) (plane x y * B)
    omega
  have fk : finrank K f.ker ≤ finrank K (conductor N (plane x y)) := left_kernel _ _ _ _
  have gk : finrank K g.ker ≤ finrank K (conductor B (triple t x y)) :=
    right_kernel _ _ _ _ ht
  omega

end
end Rank38
