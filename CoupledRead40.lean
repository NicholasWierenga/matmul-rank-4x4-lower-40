module

public import PairedPlanes40

@[expose] public section

/-! A column of every represented product can be read by a linear decoder agreeing with the exact matrix on the base. -/
namespace Length39.Four
open Matrix Module MMRank Projection44 Rank38 Square39 Moving39 Rank344 Five39 High39
open High39.Last High39.Growth
noncomputable section
variable {K I : Type*} [Field K] [Fintype I]
variable {a : Square K I} {η : V K} {S : Set (V K)} {f g r s v : V K}


open Length39.Section
variable {D : Submodule K (Maps K)}

namespace Coupled

def readProduct (a : Square K I) (η : V K) (G : (I → K) →ₗ[K] V K) :
    (I → K) →ₗ[K] Maps K where
  toFun z := G.comp ((LinearMap.mulRight K z).comp (words a η))
  map_add' := by
    intro x y
    apply LinearMap.ext
    intro u
    change G (words a η u * (x+y)) = G (words a η u * x) + G (words a η u * y)
    rw [mul_add,map_add]
  map_smul' := by
    intro c x
    apply LinearMap.ext
    intro u
    change G (words a η u * (c • x)) = c • G (words a η u * x)
    rw [mul_smul_comm,map_smul]

variable (P : Coupled a η S v D f g r s)

theorem reader [IsAlgClosed K] (b : V K) :
    ∃ G : (I → K) →ₗ[K] V K,
      (∀ y ∈ B0 a η, G y = a.toCoefficients.beta.leftInverse y *ᵥ b) ∧
        P.join.range.map (readProduct a η G) ≤ D := by
  obtain ⟨x,hx⟩ := P.sys.select_plane P.hf P.hg P.diff P.left b
  obtain ⟨y,hy⟩ := P.sys.select_plane P.hg P.hf P.diff.symm P.right b
  let G₀ := ((mulVecBilin K K).flip b).comp a.toCoefficients.beta.leftInverse
  let J := ((LinearMap.id : K →ₗ[K] K).smulRight x).coprod
    ((LinearMap.id : K →ₗ[K] K).smulRight y)
  let G := G₀ - J.comp (P.pairCode.leftInverse.comp (B0 a η).mkQ)
  refine ⟨G,?_,?_⟩
  · intro z hz
    have eq : (B0 a η).mkQ z = 0 := (Submodule.Quotient.mk_eq_zero _).mpr hz
    unfold G
    rw [LinearMap.sub_apply,LinearMap.comp_apply,LinearMap.comp_apply,LinearMap.comp_apply,eq,map_zero,map_zero,sub_zero]
    rfl
  rintro _ ⟨_,⟨w,rfl⟩,rfl⟩
  let z := w.1.val
  let p := w.2.1.val
  let q := w.2.2.val
  have eq : readProduct a η G (P.join w) = column a η z b +
      ((column a η (P.left.σ p) b - tensor p x) + (column a η (P.right.σ q) b - tensor q y)) := by
    apply LinearMap.ext
    intro u
    change G₀ (words a η u * P.join w) -
        J (P.pairCode.leftInverse ((B0 a η).mkQ (words a η u * P.join w))) =
      block a η z u *ᵥ b + ((block a η (P.left.σ p) u *ᵥ b - (p ⬝ᵥ u) • x) +
        (block a η (P.right.σ q) u *ᵥ b - (q ⬝ᵥ u) • y))
    rw [P.law,LinearMap.leftInverse_apply_of_inj (LinearMap.ker_eq_bot.mpr P.pair_inj)]
    change block a η (z + (P.left.σ p + P.right.σ q)) u *ᵥ b -
      ((p ⬝ᵥ u) • x + (q ⬝ᵥ u) • y) = _
    rw [map_add,map_add,LinearMap.add_apply,LinearMap.add_apply,add_mulVec,add_mulVec]
    abel
  rw [eq]
  exact D.add_mem (P.sys.fields.sub (full_in w.1.property b))
    (D.add_mem (hx _ w.2.1.property) (hy _ w.2.2.property))

include P in
theorem bound (L : Submodule K (I → K)) (sub : L ≤ B0 a η)
    (valid : ∀ z ∈ L, ∀ b : V K, a.toCoefficients.beta.leftInverse z *ᵥ b ∈ (evalAt D r).range) :
    finrank K L ≤ 6 := by
  let T := a.toCoefficients.beta.leftInverse.domRestrict L
  have exactness (z : L) : a.toCoefficients.beta (T z) = z.val ∧
      T z ∈ matricesInto (S:=Fin 4) (coordinateHyperplane η) := by
    obtain ⟨M,hM,e⟩ := sub z.property
    have h : T z = M := by
      change a.toCoefficients.beta.leftInverse z.val = M
      rw [← e,LinearMap.leftInverse_apply_of_inj (LinearMap.ker_eq_bot.mpr a.beta_injective)]
    rw [h]
    exact ⟨e,hM⟩
  let U := coordinateOrthogonal (evalAt D r).range
  have high : 2 ≤ finrank K U := by
    rw [show U = _ from (P.sys.dual_space P.hf P.left.fr).symm]
    exact P.left.drop
  have inj : Function.Injective T := fun x y e =>
    Subtype.ext ((exactness x).1.symm.trans ((congrArg a.toCoefficients.beta e).trans (exactness y).1))
  have kill (z : L) (w : V K) (hw : w ∈ U) : w ᵥ* T z = 0 :=
    blocked_matrix (fun b => hw _ (valid _ z.property b))
  exact (image_bound P.sys.jump.window.prep.hη T inj (fun z => (exactness z).2) U kill).trans
    ((show ∀ k : ℕ, 2 ≤ k → (4-k)*3 ≤ 6 by omega) _ high)

end Coupled

end
end Length39.Four
