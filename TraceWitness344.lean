module

public import TraceEigen344
public import Mathlib.LinearAlgebra.Dual.Lemmas

@[expose] public section

/-! A three-space containing the identity and commuting after
a projection with at most one-dimensional kernel either commutes
exactly or has a plane of low projected evaluation ranks. -/
namespace Rect33.Commuting
open Module
noncomputable section
variable {K W U Y : Type*} [Field K] [AddCommGroup W] [Module K W] [FiniteDimensional K W]
variable [AddCommGroup Y] [Module K Y]
variable [AddCommGroup U] [Module K U] [FiniteDimensional K U]

theorem witness [IsAlgClosed K] [CharZero K] (q : W →ₗ[K] Y)
    (wd : finrank K W = 4) (small : finrank K q.ker ≤ 1)
    (R S : End K W) (sym : ∀ v, q (R (S v)) = q (S (R v)))
    (ne : R * S ≠ S * R) :
    ∃ l : Dual K W, l ≠ 0 ∧ finrank K (q.domRestrict l.ker).range ≤ 2 ∧
      ∃ c d : K, (∀ x, l (R x) = c * l x) ∧ (∀ x, l (S x) = d * l x) := by
  let T := R * S - S * R
  have tn : T ≠ 0 := sub_ne_zero.mpr ne
  obtain ⟨v,hv⟩ := DFunLike.ne_iff.mp tn
  let b := T v
  have bn : b ≠ 0 := hv
  have mem (x : W) : T x ∈ q.ker := by
    change q (R (S x) - S (R x)) = 0
    rw [map_sub,sym,sub_self]
  obtain ⟨g,gn,_⟩ := Submodule.exists_le_ker_of_notMem
    (show b ∉ (⊥ : Submodule K W) from bn)
  let m := (g b)⁻¹ • g
  have one : m b = 1 := inv_mul_cancel₀ gn
  let f := m.comp T
  have fn : f ≠ 0 := fun h => one_ne_zero (one.symm.trans (DFunLike.congr_fun h v))
  have line : Submodule.span K {b} = q.ker :=
    Submodule.eq_of_le_of_finrank_le ((Submodule.span_singleton_le_iff_mem _ _).mpr (mem v))
      (small.trans_eq (finrank_span_singleton bn).symm)
  have eq : R * S - S * R = f.smulRight b := by
    apply LinearMap.ext
    intro x
    obtain ⟨c,hc⟩ := Submodule.mem_span_singleton.mp (line.ge (mem x))
    change T x = m (T x) • b
    rw [← hc,map_smul,one,smul_eq_mul,mul_one]
  obtain ⟨l,ln,lb,rest⟩ := left_eigen eq fn
  refine ⟨l,ln,?_,rest⟩
  have bot : (q.domRestrict l.ker).ker ≠ ⊥ :=
    (Submodule.ne_bot_iff _).mpr ⟨⟨b,lb⟩,mem v,fun e => bn (congrArg Subtype.val e)⟩
  have low := Submodule.one_le_finrank_iff.mpr bot
  have d := Module.Dual.finrank_ker_add_one_of_ne_zero ln
  have sz := (q.domRestrict l.ker).finrank_range_add_finrank_ker
  omega

omit [FiniteDimensional K W] in
theorem spanning (A : U →ₗ[K] End K W) (ud : finrank K U = 3)
    (e : U) (en : e ≠ 0) (ae : A e = 1) (x y : U) (ne : A x * A y ≠ A y * A x) :
    ∀ z, ∃ a b c : K, z = a • e + b • x + c • y := by
  let L := Submodule.span K {e}
  have nx : x ∉ L := by
    intro h
    obtain ⟨r,rfl⟩ := Submodule.mem_span_singleton.mp h
    apply ne
    rw [map_smul,ae,smul_mul_assoc,one_mul,mul_smul_comm,mul_one]
  let P := L ⊔ Submodule.span K {x}
  have ny : y ∉ P := by
    intro h
    obtain ⟨_,hu,_,hv,rfl⟩ := Submodule.mem_sup.mp h
    obtain ⟨r,rfl⟩ := Submodule.mem_span_singleton.mp hu
    obtain ⟨s,rfl⟩ := Submodule.mem_span_singleton.mp hv
    apply ne
    rw [map_add,map_smul,map_smul,ae,mul_add,add_mul,smul_mul_assoc,smul_mul_assoc,
      mul_smul_comm,mul_smul_comm,mul_one,one_mul]
  have all : P ⊔ Submodule.span K {y} = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    rw [Submodule.finrank_sup_span_singleton ny,show P = L ⊔ _ from rfl,
      Submodule.finrank_sup_span_singleton nx,show finrank K L = 1 from finrank_span_singleton en,ud]
  intro z
  obtain ⟨_,hz,_,h3,rfl⟩ := Submodule.mem_sup.mp
    (show z ∈ P ⊔ Submodule.span K {y} from all.ge (Submodule.mem_top))
  obtain ⟨_,h1,_,h2,rfl⟩ := Submodule.mem_sup.mp hz
  obtain ⟨a,rfl⟩ := Submodule.mem_span_singleton.mp h1
  obtain ⟨b,rfl⟩ := Submodule.mem_span_singleton.mp h2
  obtain ⟨c,rfl⟩ := Submodule.mem_span_singleton.mp h3
  exact ⟨a,b,c,rfl⟩

end
end Rect33.Commuting
#print axioms Rect33.Commuting.witness
