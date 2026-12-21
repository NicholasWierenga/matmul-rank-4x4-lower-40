module

public import OneValue

@[expose] public section

/-! Bilinear readings from a space of column maps. The row
parameter can be a three-space or the full four-space. -/
namespace High39.Tests
open Matrix Module MMRank Projection44 Rank38 Square39 Moving39 Rank344 Five39
noncomputable section
variable {K X : Type*} [Field K] [AddCommGroup X] [Module K X] [FiniteDimensional K X]
variable (D : Submodule K (X →ₗ[K] V K)) (J : X →ₗ[K] V K)

abbrev Space (K X : Type*) [Field K] [AddCommGroup X] [Module K X] :=
  X →ₗ[K] V K →ₗ[K] V K

def Q : X →ₗ[K] V K →ₗ[K] Dual K D where
  toFun u := LinearMap.flip
    { toFun := fun A => dotProductBilin K K (A.val u)
      map_add' := by
        intro A B
        rw [Submodule.coe_add,LinearMap.add_apply,map_add]
      map_smul' := by
        intro c A
        rw [Submodule.coe_smul,LinearMap.smul_apply,map_smul];rfl }
  map_add' := by
    intro u w
    apply LinearMap.ext
    intro x
    apply LinearMap.ext
    intro A
    change A.val (u+w) ⬝ᵥ x = A.val u ⬝ᵥ x + A.val w ⬝ᵥ x
    rw [map_add,add_dotProduct]
  map_smul' := by
    intro c u
    apply LinearMap.ext
    intro x
    apply LinearMap.ext
    intro A
    change A.val (c • u) ⬝ᵥ x = c • (A.val u ⬝ᵥ x)
    rw [map_smul,smul_dotProduct]

def unpack (g : Fin 4 → D) : Dual K D →ₗ[K] V K :=
  LinearMap.pi fun j => LinearMap.applyₗ (g j)

def pack : (Fin 4 → D) →ₗ[K] Space K X where
  toFun g := ((unpack D g).compRight K).comp (Q D)
  map_add' := by
    intro g h
    apply LinearMap.ext
    intro u
    apply LinearMap.ext
    intro x
    funext j
    exact map_add (Q D u x) (g j) (h j)
  map_smul' := by
    intro c g
    apply LinearMap.ext
    intro u
    apply LinearMap.ext
    intro x
    funext j
    exact map_smul (Q D u x) c (g j)

def diag : V K →ₗ[K] Space K X where
  toFun s := (diagonal K s).comp J
  map_add' := by intros;rw [map_add,LinearMap.add_comp]
  map_smul' := by intros;rw [map_smul,LinearMap.smul_comp];rfl

def atPair (u : X) (x : V K) : Space K X →ₗ[K] V K :=
  (LinearMap.applyₗ x).comp (LinearMap.applyₗ u)

abbrev both := (pack D).range ⊔ (diag J).range

omit [FiniteDimensional K X] in
theorem pack_inj : Function.Injective (pack D) := by
  intro g h e
  funext j
  apply Subtype.ext
  apply LinearMap.ext
  intro u
  funext i
  have a : (g j).val u ⬝ᵥ Pi.single i 1 = (h j).val u ⬝ᵥ Pi.single i 1 :=
    congrFun (DFunLike.congr_fun (DFunLike.congr_fun e u) (Pi.single i 1)) j
  rwa [dotProduct_single,dotProduct_single,mul_one,mul_one] at a

omit [FiniteDimensional K X] in
theorem diag_inj (p : X) (np : J p ≠ 0) : Function.Injective (diag J) := by
  intro s t e
  funext i
  have h : (s ⬝ᵥ Pi.single i 1) • J p = (t ⬝ᵥ Pi.single i 1) • J p :=
    DFunLike.congr_fun (DFunLike.congr_fun e p) (Pi.single i 1)
  rw [dotProduct_single,dotProduct_single,mul_one,mul_one] at h
  exact smul_left_injective K np h

end
end High39.Tests
