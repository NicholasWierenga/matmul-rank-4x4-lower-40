module

public import SingleWord40

@[expose] public section

/-! Openness of lower bounds on the dimension of the projected
column space, on a window of constant conductor dimension. -/
namespace Length39.Small.Single
open Matrix Module MMRank Projection44 Rank38 Square39 Moving39 High39 High39.Last
noncomputable section
variable {K I : Type*} [Field K] [Fintype I]
variable {a : Square K I} {η f : V K} {J : Chart K} {R : Test K}
variable {D : End K (V K)} {h k : V K} {z : I → K}


abbrev Pack (K I : Type*) := Fin 4 → I → K

def gather (a : Square K I) (η : V K) : Pack K I →ₗ[K] End K (V K) where
  toFun t := ∑ i, column a η (t i) (Pi.single i 1)
  map_add' := by
    intro u v
    apply LinearMap.ext
    intro p
    simp only [LinearMap.sum_apply,LinearMap.add_apply,High39.Last.column,LinearMap.comp_apply,Pi.add_apply,
      map_add,Finset.sum_add_distrib]
  map_smul' := by
    intro x t
    apply LinearMap.ext
    intro p
    simp only [LinearMap.sum_apply,LinearMap.smul_apply,High39.Last.column,LinearMap.comp_apply,Pi.smul_apply,
      map_smul,Finset.smul_sum,RingHom.id_apply]

def columnTest (a : Square K I) (η r : V K) :
    V K →ₗ[K] Pack K I →ₗ[K]
      (Fin 4 → V K →ₗ[K] ((I → K) ⧸ B0 a η)) × End K (V K) where
  toFun p :=
    { toFun := fun t => (fun i => projectedTest a η r p (t i), (gather a η t).comp (rowProject r p))
      map_add' := by
        intro x y
        apply Prod.ext
        · funext i
          exact map_add _ _ _
        change (gather a η (x+y)).comp (rowProject r p) = _
        rw [map_add,LinearMap.add_comp]
        rfl
      map_smul' := by
        intro c x
        apply Prod.ext
        · funext i
          exact map_smul (projectedTest a η r p) c (x i)
        change (gather a η (c • x)).comp (rowProject r p) = _
        rw [map_smul,LinearMap.smul_comp]
        rfl }
  map_add' := by
    intro x y
    apply LinearMap.ext
    intro z
    apply Prod.ext
    · funext i
      exact DFunLike.congr_fun (map_add (projectedTest _ _ _) _ _) _
    change (gather a η z).comp (rowProject r (x+y)) = _
    rw [map_add,LinearMap.comp_add]
    rfl
  map_smul' := by
    intro c x
    apply LinearMap.ext
    intro z
    apply Prod.ext
    · funext i
      exact DFunLike.congr_fun (map_smul (projectedTest _ _ _) _ _) _
    change (gather a η z).comp (rowProject r (c • x)) = _
    rw [map_smul,LinearMap.comp_smul]
    rfl

def includeWords (Z : Submodule K (I → K)) : (Fin 4 → Z) →ₗ[K] Pack K I where
  toFun t i := (t i).val
  map_add' := by intros;rfl
  map_smul' := by intros;rfl

def readings (a : Square K I) (η f : V K) :
    (Fin 4 → atZ a η f) →ₗ[K] ↥(coordinateHyperplane f) →ₗ[K] V K where
  toFun t := (gather a η (includeWords _ t)).domRestrict (coordinateHyperplane f)
  map_add' := by intros;rw [map_add,map_add];rfl
  map_smul' := by intros;rw [map_smul,map_smul];rfl

theorem readings_range (a : Square K I) (η f : V K) :
    (readings a η f).range = projectedMaps a η f := by
  apply le_antisymm
  · rintro _ ⟨t,rfl⟩
    let E := fun i => (column a η (t i).val (Pi.single i 1)).domRestrict (coordinateHyperplane f)
    have eq : readings a η f t = ∑ i, E i := by
      apply LinearMap.ext
      intro x
      change (∑ i, column a η (t i).val (Pi.single i 1)) x.val = _
      rw [LinearMap.sum_apply,LinearMap.sum_apply]
      rfl
    rw [eq]
    exact Submodule.sum_mem _ fun i _ => Submodule.subset_span ⟨_,(t i).property,_,rfl⟩
  apply Submodule.span_le.mpr
  rintro _ ⟨z,hz,y,rfl⟩
  let t : Fin 4 → atZ a η f := fun i => y i • (⟨z,hz⟩ : atZ a η f)
  refine ⟨t,?_⟩
  apply LinearMap.ext
  intro x
  change (∑ i, column a η (y i • z) (Pi.single i 1)) x.val = block a η z x.val *ᵥ y
  rw [LinearMap.sum_apply]
  funext j
  simp only [Finset.sum_apply,High39.Last.column,LinearMap.comp_apply,map_smul,LinearMap.smul_apply]
  change (∑ i, (y i • (block a η z x.val *ᵥ Pi.single i 1)) j) = _
  simp [Matrix.mulVec,dotProduct,mul_comm]

theorem test_iff (r f : V K) (nf : r ⬝ᵥ f ≠ 0) (a : Square K I) (η : V K)
    (z : Pack K I) : z ∈ (columnTest a η r f).ker ↔
      (∀ i, z i ∈ atZ a η f) ∧ ∀ v ∈ coordinateHyperplane f, gather a η z v = 0 := by
  rw [LinearMap.mem_ker]
  change ((fun i => projectedTest a η r f (z i)), (gather a η z).comp (rowProject r f)) =
    ((0 : Fin 4 → V K →ₗ[K] ((I → K) ⧸ B0 a η)), (0 : End K (V K))) ↔ _
  rw [Prod.mk.injEq]
  apply and_congr
  · rw [funext_iff,← projected_ker a η r f nf]
    rfl
  rw [LinearMap.ext_iff,← row_range r f nf]
  constructor
  · rintro h _ ⟨v,rfl⟩
    exact h v
  exact fun h v => h _ (LinearMap.mem_range_self _ v)

theorem reading_zero (f : V K) (a : Square K I) (η : V K) (t : Fin 4 → atZ a η f) :
    t ∈ (readings a η f).ker ↔
      ∀ v ∈ coordinateHyperplane f, gather a η (includeWords _ t) v = 0 := by
  rw [LinearMap.mem_ker,LinearMap.ext_iff]
  exact ⟨fun h v hv => h ⟨v,hv⟩,fun h v => h v.val v.property⟩

theorem test_kernel (r f : V K) (nf : r ⬝ᵥ f ≠ 0) (a : Square K I) (η : V K) :
    (columnTest a η r f).ker = (readings a η f).ker.map (includeWords (atZ a η f)) := by
  apply Submodule.ext
  intro z
  rw [test_iff _ _ nf]
  constructor
  · rintro ⟨mem,h⟩
    let t := fun i => (⟨z i,mem i⟩ : atZ a η f)
    exact ⟨t,(reading_zero f a η t).mpr h,rfl⟩
  rintro ⟨t,ht,rfl⟩
  exact ⟨fun i => (t i).property,(reading_zero f a η t).mp ht⟩

theorem test_size (r f : V K) (nf : r ⬝ᵥ f ≠ 0) (a : Square K I) (η : V K) :
    finrank K (projectedMaps a η f) + finrank K (columnTest a η r f).ker =
      4 * finrank K (atZ a η f) := by
  have inj : Function.Injective (includeWords (atZ a η f)) :=
    fun _ _ e => funext fun i => Subtype.ext (congrFun e i)
  rw [test_kernel _ _ nf,← (Submodule.equivMapOfInjective _ inj _).finrank_eq,
    ← readings_range,LinearMap.finrank_range_add_finrank_ker]
  simp [Module.finrank_pi_fintype]

theorem test_open {S : Set (V K)} {n k : ℕ} (W : Moving39.Window a η S n)
    (hf : f ∈ S) (high : k ≤ finrank K (projectedMaps a η f)) :
    ∃ T : Set (V K), OpenLine K T ∧ T.Nonempty ∧ T ⊆ S ∧
      ∀ g ∈ T, k ≤ finrank K (projectedMaps a η g) := by
  obtain ⟨r,hr⟩ := exists_dotProduct_eq_one _ (W.center f hf).1
  have hn : r ⬝ᵥ f ≠ 0 := by rw [hr];exact one_ne_zero
  let U := {g : V K | r ⬝ᵥ g ≠ 0}
  let V' := {g : V K | finrank K (columnTest a η r g).ker ≤ 4*n-k}
  have u : OpenLine K U := outside_open (coordinateHyperplane r)
  have v : OpenLine K V' := kernel_open _ _
  have test (g : V K) (nz : r ⬝ᵥ g ≠ 0) := test_size r g nz a η
  have e := test f hn
  rw [W.dim _ hf] at e
  refine ⟨S ∩ U ∩ V',(W.line.inter u).inter v,⟨f,⟨hf,hn⟩,?_⟩,fun _ m => m.1.1,?_⟩
  · change finrank K (columnTest a η r f).ker ≤ 4*n-k
    omega
  rintro g ⟨⟨hg,ng⟩,small⟩
  change finrank K (columnTest a η r g).ker ≤ 4*n-k at small
  have e' := test g ng
  rw [W.dim _ hg] at e'
  omega


end
end Length39.Small.Single

#print axioms Length39.Small.Single.test_open


/-! A generic projected second conductor of dimension two has at
least two independent physical column maps. -/
namespace Length39.Small.Single
open Matrix Module MMRank Projection44 Rank38 Square39 Moving39 High39 High39.Last
noncomputable section
variable {K I : Type*} [Field K] [Fintype I]
variable {a : Square K I} {η f : V K} {J : Chart K} {R : Test K}
variable {D : End K (V K)} {h k : V K} {z : I → K}


theorem columns_scale (a : Square K I) (η f : V K) (c : I → Kˣ) :
    projectedMaps (a.rescale c) η f ≤ projectedMaps a η f := by
  apply Submodule.span_le.mpr
  rintro _ ⟨z,hz,y,rfl⟩
  obtain ⟨w,rfl⟩ := (coordinateScale c).surjective z
  have hw := (mem_rescaled a η c f w).mp hz
  apply Submodule.subset_span
  refine ⟨w,hw,y,?_⟩
  apply LinearMap.ext
  intro v
  have eq : block a η w v.val = block (a.rescale c) η (coordinateScale c w) v.val := by
    apply a.beta_injective
    rw [block_beta a η hw v.property]
    exact ((block_beta (a.rescale c) η hz v.property).trans
      (rescale_product a η c v.val w)).symm
  exact congrArg (fun A => A *ᵥ y) eq

theorem columns_lift (a : Square K I) (η f : V K) (c : I → Kˣ) :
    projectedMaps a η f ≤ projectedMaps (a.rescale c) η f := by
  apply Submodule.span_le.mpr
  rintro _ ⟨z,hz,y,rfl⟩
  have hw := (mem_rescaled a η c f z).mpr hz
  apply Submodule.subset_span
  refine ⟨_,hw,y,?_⟩
  apply LinearMap.ext
  intro v
  have eq : block (a.rescale c) η (coordinateScale c z) v.val = block a η z v.val := by
    apply a.beta_injective
    rw [block_beta a η hz v.property]
    exact (block_beta (a.rescale c) η hw v.property).trans
      (rescale_product a η c v.val z)
  exact congrArg (fun A => A *ᵥ y) eq

end
end Length39.Small.Single

namespace Length39.Small
open Matrix Module MMRank Projection44 Rank38 Square39 Moving39 High39 High39.Last Single
noncomputable section
variable {K I : Type*} [Field K] [Fintype I]
variable {a : Square K I} {η : V K} {S : Set (V K)}

theorem two_maps [CharZero K] [Uncountable K] (A : Data a η S 2)
    (rect : RectBound K 3 33) :
    ∃ T : Set (V K), OpenLine K T ∧ T.Nonempty ∧ T ⊆ S ∧
      ∀ f ∈ T, 2 ≤ finrank K (projectedMaps a η f) := by
  obtain ⟨f,hf,free⟩ := Three.free_open (Three.entries a ∪ Set.range η)
    ((Three.entries_finite a).union (Set.finite_range _)) S A.win.line A.win.live
  obtain ⟨fn,c,J,R,_,rd,safe⟩ := A.win.center _ hf
  have two := (dim_rescaled a η c f).trans (A.win.dim f hf)
  have low := no_single rect rd A.size fn ((flexible_of_free free).scale c) A.thin safe two
  exact test_open A.win hf (low.trans (Submodule.finrank_mono (columns_scale a η f c)))

end
end Length39.Small

#print axioms Length39.Small.two_maps

