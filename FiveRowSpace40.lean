module

public import FiveSymmetric40

@[expose] public section

/-! If a pair of rows becomes dependent modulo a fixed line,
then both rows already lie on the line. Unless the pair space
contains two independent such pairs, this limits the skew kernel. -/

namespace Length39.FiveFour
open Matrix Module MMRank Projection44 Rank38 Square39 Moving39 Rank344 Five39 High39
open High39.Last High39.Growth High39.Planes
noncomputable section
open scoped Classical
variable {K I : Type*} [Field K] [Fintype I]
variable {a : Square K I} {η : V K} {J : Chart K} {u v : P3 K}
variable {S T : Set (V K)} {b f x y : V K} {R : Test K}

variable (L : Submodule K (V K)) (D : Submodule K (V K × V K))

def RegularMod : Prop :=
  ∀ p ∈ D, ∀ c d : K, (c ≠ 0 ∨ d ≠ 0) → c • p.1 + d • p.2 ∈ L → p.1 ∈ L ∧ p.2 ∈ L

theorem skew_sides (xn : x ≠ 0) (out : y ∉ Submodule.span K {x}) (p : V K × V K)
    (hp : p ∈ D) : p.1 ∈ (skew D x y).range ∧ p.2 ∈ (skew D x y).range := by
  have other : x ∉ Submodule.span K {y} := by
    intro hx
    obtain ⟨c,hc⟩ := Submodule.mem_span_singleton.mp hx
    have cn : c ≠ 0 := fun e => xn (by rw [← hc,e,zero_smul])
    exact out (Submodule.mem_span_singleton.mpr ⟨c⁻¹,by rw [← hc,inv_smul_smul₀ cn]⟩)
  obtain ⟨φ,hφ,hx⟩ := Submodule.exists_le_ker_of_notMem out
  obtain ⟨ψ,hψ,hy⟩ := Submodule.exists_le_ker_of_notMem other
  have hz : φ x = 0 := hx (Submodule.mem_span_singleton_self _)
  have hw : ψ y = 0 := hy (Submodule.mem_span_singleton_self _)
  let z : D := ⟨p,hp⟩
  constructor
  · refine ⟨φ.smulRight (-(φ y)⁻¹ • z),?_⟩
    change (φ x • -(φ y)⁻¹ • z).val.2 - (φ y • -(φ y)⁻¹ • z).val.1 = z.val.1
    rw [hz,zero_smul,smul_smul,mul_neg,mul_inv_cancel₀ hφ,neg_smul,one_smul]
    simp
  refine ⟨ψ.smulRight ((ψ x)⁻¹ • z),?_⟩
  change (ψ x • (ψ x)⁻¹ • z).val.2 - (ψ y • (ψ x)⁻¹ • z).val.1 = z.val.2
  rw [hw,zero_smul,smul_smul,mul_inv_cancel₀ hψ,one_smul]
  simp

theorem quotient_pairs (reg : RegularMod L D)
    (P : End K (V K)) (ker : P.ker = L) :
    NoPairZero (D.map (P.prodMap P)) := by
  rintro ⟨_,p,hp,rfl⟩ c d nz eq
  have he : c • p.1 + d • p.2 ∈ L := by
    rw [← ker,LinearMap.mem_ker,map_add,map_smul,map_smul]
    exact eq
  obtain ⟨a,b⟩ := reg p hp c d nz he
  rw [← ker,LinearMap.mem_ker] at a b
  exact Subtype.ext (Prod.ext a b)

theorem projection (bn : b ≠ 0) :
    ∃ P : End K (V K), P.ker = Submodule.span K {b} ∧ finrank K P.range = 3 := by
  obtain ⟨g,hg⟩ := exists_dotProduct_eq_one _ bn
  let P : End K (V K) := LinearMap.id - (dotProductBilin K K g).smulRight b
  have eq : P.ker = Submodule.span K {b} := by
    apply le_antisymm
    · intro z hz
      exact Submodule.mem_span_singleton.mpr ⟨g ⬝ᵥ z,(sub_eq_zero.mp hz).symm⟩
    apply (Submodule.span_singleton_le_iff_mem _ _).mpr
    change b - (g ⬝ᵥ b) • b = 0
    rw [hg,one_smul,sub_self]
  have d := P.finrank_range_add_finrank_ker
  rw [show finrank K (V K) = 4 by simp [V],eq,finrank_span_singleton bn] at d
  exact ⟨P,eq,by omega⟩

theorem pair_size_mod [IsAlgClosed K] (bn : b ≠ 0) (reg : RegularMod (Submodule.span K {b}) D)
    (xn : x ≠ 0) (out : y ∉ Submodule.span K {x}) :
    let L := Submodule.span K {b}
    let e := finrank K ↥(D ⊓ L.prod L : Submodule K (V K × V K))
    finrank K D ≤ 2 + e ∧
      (e ≤ 1 → 2 ≤ finrank K D → finrank K D < finrank K (skew D x y).range) := by
  intro L e
  obtain ⟨P,hk,dp⟩ := projection bn
  let R := (skew D x y).range
  let E := D.map (P.prodMap P)
  have pp : NoPairZero E := quotient_pairs _ _ reg P hk
  have both : (P.prodMap P).ker = L.prod L := by
    ext p
    rw [LinearMap.mem_ker,LinearMap.prodMap_apply,Prod.mk_eq_zero]
    change P p.1 = 0 ∧ P p.2 = 0 ↔ p.1 ∈ L ∧ p.2 ∈ L
    rw [← LinearMap.mem_ker,← LinearMap.mem_ker,hk]
  have d : finrank K E + e = finrank K D := by
    have a := count_kernel (P.prodMap P) D
    rw [both] at a
    exact a
  have small := pair_strict E pp P.range (by omega)
    (by rintro ⟨_,p,_,rfl⟩;exact ⟨_,rfl⟩) (by rintro ⟨_,p,_,rfl⟩;exact ⟨_,rfl⟩)
  refine ⟨by omega,?_⟩
  intro e1 big
  have left (p : E) : p.val.1 ∈ R.map P := by
    obtain ⟨p,q,hq,rfl⟩ := p
    exact ⟨_,(skew_sides D xn out _ hq).1,rfl⟩
  have right (p : E) : p.val.2 ∈ R.map P := by
    obtain ⟨p,q,hq,rfl⟩ := p
    exact ⟨_,(skew_sides D xn out _ hq).2,rfl⟩
  have pos : 0 < finrank K (R.map P) := by
    let _ := Module.nontrivial_of_finrank_pos (show 0 < finrank K E by omega)
    obtain ⟨p,pn⟩ := exists_ne (0 : E)
    apply Submodule.one_le_finrank_iff.mpr
    exact (R.map P).ne_bot_iff.mpr ⟨_,left p,fun h => pn (first_inj E pp h)⟩
  have inc := pair_strict E pp _ pos left right
  have le : e ≤ finrank K ↥(R ⊓ P.ker : Submodule K (V K)) := by
    by_cases z : e = 0
    · omega
    obtain ⟨p,hp,pn⟩ := (D ⊓ L.prod L).ne_bot_iff.mp (Submodule.one_le_finrank_iff.mp
      (show 1 ≤ e by omega))
    have sub := skew_sides D xn out _ hp.1
    have non : (R ⊓ P.ker : Submodule K (V K)) ≠ ⊥ := by
      rw [hk]
      intro eq
      have m1 : p.1 ∈ (⊥ : Submodule K (V K)) := eq.le (show p.1 ∈ R ⊓ L from ⟨sub.1,hp.2.1⟩)
      have m2 : p.2 ∈ (⊥ : Submodule K (V K)) := eq.le (show p.2 ∈ R ⊓ L from ⟨sub.2,hp.2.2⟩)
      rw [Submodule.mem_bot] at m1 m2
      exact pn (Prod.ext m1 m2)
    exact e1.trans (Submodule.one_le_finrank_iff.mpr non)
  exact (show finrank K D < finrank K R by have := count_kernel P R;omega)


end
end Length39.FiveFour

#print axioms Length39.FiveFour.pair_size_mod
