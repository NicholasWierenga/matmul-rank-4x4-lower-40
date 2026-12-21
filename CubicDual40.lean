module

public import CubicProlong40

@[expose] public section

/-! Each alternating relation on the physical first matrices,
with one middle row, reads a linear form on the second quotient.
Its coefficients are a linear family of words. -/
namespace Length39.Small.Pin
open Matrix Module MMRank Projection44 Polynomial Forms Rank38 Square39 Moving39 High39
open High39.Last
noncomputable section
variable {K I : Type*} [Field K] [Fintype I]
variable {a : Square K I} {η : V K} {S : Set (V K)} {f v : V K}

open Length39.Second
attribute [local instance] Length39.Second.remGroup Length39.Second.famGroup


open scoped Classical

abbrev Relations (K : Type*) (I : Type*) [Field K] := V K →ₗ[K] I → K
abbrev Assignment (K : Type*) [Field K] := V K →ₗ[K] M4 K

def Permitted (E : Submodule K (M4 K)) (F : Dual K (Assignment K)) :=
  (∀ Z : Assignment K, (∀ x, Z x ∈ E) → F Z = 0) ∧
  (∀ Z : Assignment K, (∀ x y, x ᵥ* Z y = y ᵥ* Z x) → F Z = 0)

def label (a : Square K I) (η : V K) (f : V K) (i : I) : Second.space a η :=
  ⟨Second.delta a η f (Pi.single i 1),lies a η f ⟨_,rfl⟩⟩

def dualMap (a : Square K I) (η : V K) :
    Dual K (Second.space a η) →ₗ[K] Relations K I where
  toFun ψ :=
    { toFun := fun f i => ψ (label a η f i)
      map_add' := by
        intro f g
        funext i
        change ψ (label a η (f+g) i) = ψ (label a η f i) + ψ (label a η g i)
        rw [← map_add]
        apply congrArg ψ
        apply Subtype.ext
        exact DFunLike.congr_fun (map_add (Second.delta a η) f g) (Pi.single i 1)
      map_smul' := by
        intro c f
        funext i
        change ψ (label a η (c • f) i) = c • ψ (label a η f i)
        rw [← map_smul]
        apply congrArg ψ
        apply Subtype.ext
        exact DFunLike.congr_fun (map_smul (Second.delta a η) c f) (Pi.single i 1) }
  map_add' := by intros; rfl
  map_smul' := by intros;rfl

abbrev active (a : Square K I) (η : V K) := (dualMap a η).range

theorem cap_active [IsAlgClosed K] {g q : K[X]} (A : Model5 a η S g q) :
    finrank K (active a η) ≤ 10 := by
  apply (LinearMap.finrank_range_le _).trans
  rw [Subspace.dual_finrank_eq]
  exact A.ten

theorem rise {F : Dual K (Assignment K)} (good : Permitted (Rank344.Phys a η) F)
    (h : coordinateHyperplane η) :
    ∃ ψ : Dual K (Second.Target a η), ∀ f w,
      ψ (Second.delta a η f w) = F (tensor f (measure a η w h)) := by
  let E := Rank344.Phys a η
  let Q : Assignment K →ₗ[K] V K →ₗ[K] M4 K ⧸ E := E.mkQ.compRight K
  have inc : Q.ker ≤ F.ker := by
    intro Z hz
    apply LinearMap.mem_ker.mpr
    exact good.1 Z (fun x => (Submodule.Quotient.mk_eq_zero E).mp
      (DFunLike.congr_fun (LinearMap.mem_ker.mp hz) x))
  obtain ⟨L,hL⟩ := factor Q F inc
  let hread : Second.Family a η →ₗ[K] V K →ₗ[K] M4 K ⧸ E :=
    (LinearMap.applyₗ h).compRight K
  let G := L.comp hread
  have sub : (images a η).mkQ.ker ≤ G.ker := by
    rw [Submodule.ker_mkQ]
    rintro _ ⟨w,rfl⟩
    let T : Assignment K := (firstPass a η w).flip h
    change L (Q T) = 0
    rw [hL]
    exact good.2 T (symmetric a η w h)
  obtain ⟨ψ,hψ⟩ := factor _ _ sub
  refine ⟨ψ,?_⟩
  intro f w
  refine (hψ (tensor f (residual a η w))).trans (Eq.trans ?_ (hL _))
  apply congrArg L
  apply LinearMap.ext
  intro u
  exact (map_smul E.mkQ (f ⬝ᵥ u) (measure a η w h)).symm


def seen (a : Square K I) (η : V K) (h : coordinateHyperplane η)
    (F : Dual K (Assignment K)) : Relations K I :=
  LinearMap.pi fun i => F.comp (tensor.flip (atom a η i h))

theorem seen_active {F : Dual K (Assignment K)} (good : Permitted (Rank344.Phys a η) F)
    (h : coordinateHyperplane η) : seen a η h F ∈ active a η := by
  obtain ⟨ψ,e⟩ := rise good h
  refine ⟨ψ.domRestrict _,?_⟩
  apply LinearMap.ext
  intro p
  funext i
  change ψ (Second.delta a η p (Pi.single i 1)) = F (tensor p (atom a η i h))
  rw [e,Second.measure,Fintype.linearCombination_apply]
  simp [Pi.single_apply]

def scalar (u v x : V K) : Dual K (Assignment K) :=
  (dotProductBilin K K x).comp
    ((vecMulBilin K K v).comp (LinearMap.applyₗ u))

def swap (u v x : V K) : Dual K (Assignment K) := scalar u v x - scalar v u x

def col (a : Square K I) (x h : V K) := a.toCoefficients.beta (vecMulVec x h)

def pulse (a : Square K I) (η u v x h : V K) : Relations K I :=
  tensor u (words a η v * col a x h) - tensor v (words a η u * col a x h)


theorem scalar_val (u v x : V K) (Z : Assignment K) :
    scalar u v x Z = x ⬝ᵥ (v ᵥ* Z u) := rfl

theorem swap_val (u v x : V K) (Z : Assignment K) :
    swap u v x Z = x ⬝ᵥ (v ᵥ* Z u) - x ⬝ᵥ (u ᵥ* Z v) := rfl

theorem seen_scalar (h : coordinateHyperplane η) (u v x : V K) :
    seen a η h (scalar u v x) = tensor u (words a η v * col a x h.val) := by
  apply LinearMap.ext
  intro p
  funext i
  change x ⬝ᵥ (v ᵥ* ((p ⬝ᵥ u) • vecMulVec (pts a η i) (h.val ᵥ* a.V i))) =
    (u ⬝ᵥ p) • (words a η v i * trace (a.V i * vecMulVec x h.val))
  rw [dotProduct_comm p u,words_apply,mul_vecMulVec,trace_vecMulVec,dotProduct_comm _ h.val,dotProduct_mulVec h.val (a.V i) x,
    vecMul_smul,vecMul_vecMulVec,dotProduct_smul,dotProduct_smul,dotProduct_comm x]
  simp only [smul_eq_mul]

theorem seen_swap (h : coordinateHyperplane η) (u v x : V K) :
    seen a η h (swap u v x) = pulse a η u v x h.val := by
  unfold pulse
  rw [← seen_scalar,← seen_scalar]
  rfl

theorem pure {u v x : V K}
    (hu : ∀ C ∈ Rank344.Phys a η, x ⬝ᵥ (u ᵥ* C) = 0)
    (hv : ∀ C ∈ Rank344.Phys a η, x ⬝ᵥ (v ᵥ* C) = 0)
    (h : coordinateHyperplane η) : pulse a η u v x h.val ∈ active a η := by
  rw [← seen_swap]
  apply seen_active
  constructor
  · intro Z hZ
    rw [swap_val,hv _ (hZ _),hu _ (hZ _),sub_self]
  intro Z hZ
  rw [swap_val,hZ,sub_self]


end
end Length39.Small.Pin
#print axioms Length39.Small.Pin.pure
