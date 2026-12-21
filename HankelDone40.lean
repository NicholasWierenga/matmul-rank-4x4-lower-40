module

public import HankelSpace40
public import HankelModel40
public import HankelCubicDivisor40

@[expose] public section

namespace Length39.Hankel
open Matrix Module MMRank Projection44 Rank38 Square39 Moving39 High39 Polynomial
open Small.Forms
noncomputable section
variable {K : Type*} [Field K]
variable {B : Submodule K (Chart K)} {d e : RowMap K}

structure System (B : Submodule K (Chart K)) where
  φ : H K 2 ≃ₗ[K] P3 K
  ψ : H K 3 ≃ₗ[K] Module.Dual K (V K)
  l : K[X] →ₗ[K] Module.Dual K B
  read : ∀ (u : H K 2) (v : H K 3) (C : B), l (u.val*v.val) C = ψ v (φ u ᵥ* C.val)
  onto : Function.Surjective (l.domRestrict (H K 5))

namespace System
variable (A : System B)
abbrev equations := H K 5 ⊓ A.l.ker

theorem number : finrank K B + finrank K A.equations = 6 := by
  let T := A.l.domRestrict (H K 5)
  have h := T.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr A.onto,finrank_top,Subspace.dual_finrank_eq,Small.Forms.dim] at h
  have eq : T.ker.map (H K 5).subtype = A.equations := by
    unfold T equations
    rw [LinearMap.ker_domRestrict,Submodule.map_comap_eq,Submodule.range_subtype,inf_comm]
  rw [← eq,Submodule.finrank_map_subtype_eq]
  exact h

end System

end
end Length39.Hankel

namespace Length39.Hankel
open Matrix Module MMRank Projection44 Rank38 Square39 Moving39 High39 Polynomial
open Small.Forms
noncomputable section
variable {K : Type*} [Field K]
variable {B : Submodule K (Chart K)} {d e : RowMap K}

namespace System
variable (A : System B)

theorem good_of_divisor (a : K[X]) (ha : a ∈ H K 2) (an : a ≠ 0)
    (inc : A.equations ≤ piece a 3) : good B (A.φ ⟨a,ha⟩) := by
  have nz : (⟨a,ha⟩ : H K 2) ≠ 0 := fun e => an (congrArg Subtype.val e)
  refine ⟨fun e => nz (A.φ.injective (e.trans (map_zero _).symm)),?_⟩
  let T := (Rank38.rowEval (A.φ ⟨a,ha⟩)).domRestrict B
  let L := piece a 3
  have sub : L ≤ H K 5 := by
    rintro _ ⟨x,hx,rfl⟩
    change a*x ∈ H K 5
    exact Small.Forms.mul (n:=2) (m:=3) ha hx
  have : FiniteDimensional K L := Module.Finite.of_injective
    (Submodule.inclusion sub) (Submodule.inclusion_injective sub)
  have up : T.dualMap.range ≤ L.map A.l := by
    rintro _ ⟨w,rfl⟩
    obtain ⟨v,rfl⟩ := A.ψ.surjective w
    exact ⟨a*v.val,⟨_,v.property,rfl⟩,LinearMap.ext (A.read ⟨a,ha⟩ v)⟩
  have eq : (A.l.domRestrict L).ker.map L.subtype = A.equations := by
    rw [LinearMap.ker_domRestrict,Submodule.map_comap_eq,Submodule.range_subtype,inf_comm]
    exact le_antisymm (le_inf (inf_le_right.trans sub) inf_le_left) (le_inf inf_le_right inc)
  have tk := (A.l.domRestrict L).finrank_range_add_finrank_ker
  rw [LinearMap.range_domRestrict,← Submodule.finrank_map_subtype_eq L,eq,
    show finrank K L = 3+1 from piece_dim an] at tk
  have h := Submodule.finrank_mono up
  rw [LinearMap.range_dualMap_eq_dualAnnihilator_ker] at h
  have size := Subspace.finrank_add_finrank_dualAnnihilator_eq T.ker
  have := A.number
  change 2 ≤ finrank K T.ker
  omega

theorem inside {u v : H K 2} (C : B)
    (van : ∀ q : H K 3, u.val*q.val ∈ A.equations → A.l (v.val*q.val) C = 0) :
    ∃ D ∈ B, A.φ v ᵥ* C.val = A.φ u ᵥ* D := by
  let T := (Rank38.rowEval (A.φ u)).domRestrict B
  have hit : A.φ v ᵥ* C.val ∈ T.range := by
    by_contra bad
    obtain ⟨y,yn,h⟩ := Submodule.exists_le_ker_of_notMem bad
    obtain ⟨q,rfl⟩ := A.ψ.surjective y
    apply yn
    rw [← A.read]
    apply van
    refine ⟨Small.Forms.mul (n:=2) (m:=3) u.property q.property,LinearMap.mem_ker.mpr ?_⟩
    apply LinearMap.ext
    intro d
    rw [A.read]
    exact h (show T d ∈ T.range from ⟨_,rfl⟩)
  obtain ⟨D,h⟩ := hit
  exact ⟨_,D.property,h.symm⟩

end System

end
end Length39.Hankel

namespace Length39.Hankel
open Matrix Module MMRank Projection44 Rank38 Square39 Moving39 High39 Polynomial
open Small.Forms
noncomputable section
variable {K : Type*} [Field K]
variable {B : Submodule K (Chart K)} {d e : RowMap K}

namespace System
variable (A : System B)

theorem limit [IsAlgClosed K] (L : Submodule K (V K)) (low : finrank K L ≤ 3)
    (inside : B ≤ matricesInto (S:=Fin 3) L) (A : System B) : finrank K B ≤ finrank K L := by
  let W := L.dualAnnihilator.map A.ψ.symm.toLinearMap
  let U := W.map (H K 3).subtype
  have h := Subspace.finrank_add_finrank_dualAnnihilator_eq L
  rw [show finrank K (V K) = 4 by simp [V]] at h
  have dim : finrank K U = finrank K L.dualAnnihilator := by
    unfold U W
    rw [Submodule.finrank_map_subtype_eq,LinearEquiv.finrank_map_eq]
  have un : U ≠ ⊥ := fun e => by rw [e,finrank_bot] at dim;omega
  let _ : FiniteDimensional K U := Module.Finite.map _ _
  let _ := finite_product (H K 2) U
  have inc : H K 2 * U ≤ A.equations := by
    apply Submodule.mul_le.mpr
    rintro u hu _ ⟨p,⟨w,hw,hp⟩,rfl⟩
    change u * p.val ∈ A.equations
    refine ⟨Small.Forms.mul (n:=2) (m:=3) hu p.property,LinearMap.mem_ker.mpr ?_⟩
    apply LinearMap.ext
    intro C
    rw [show A.l (u * p.val) C = _ from A.read ⟨u,hu⟩ p C]
    have eq : A.ψ p = w := by
      rw [← hp];exact A.ψ.apply_symm_apply w
    rw [eq]
    exact (Submodule.mem_dualAnnihilator _).mp hw _ ((mem_matricesInto _ _).mp
      (inside C.property) ⟨_,rfl⟩)
  have g := (product_growth U un).trans (Submodule.finrank_mono inc)
  have := A.number
  omega

end System

end
end Length39.Hankel

namespace Length39.Hankel
open Matrix Module MMRank Projection44 Rank38 Square39 Moving39 High39 Polynomial
open Small.Forms
noncomputable section
variable {K : Type*} [Field K]
variable {B : Submodule K (Chart K)} {d e : RowMap K}

namespace System
variable (A : System B)

variable {a b c : K[X]}

theorem yields (ha : a ∈ H K 2) (hc : c ∈ H K 1) (an : a ≠ 0)
    (div : ∀ h ∈ A.equations, ∃ L ∈ H K 2, h = a*c*L) :
    good B (A.φ ⟨a,ha⟩) ∧ ∀ t : H K 3, a*t.val ∈ A.equations →
      ∃ L ∈ H K 2, t.val = c*L := by
  constructor
  · apply A.good_of_divisor a ha an
    intro h hh
    obtain ⟨L,l,rfl⟩ := div h hh
    exact ⟨c*L,Small.Forms.mul (n:=1) (m:=2) hc l,(mul_assoc a c L).symm⟩
  intro t ht
  obtain ⟨L,l,e⟩ := div _ ht
  exact ⟨_,l,mul_left_cancel₀ an (e.trans (mul_assoc _ _ _))⟩

theorem common [IsAlgClosed K]
    (low : finrank K (H K 2 * A.equations) ≤ 5) :
    ∃ a ∈ H K 1, ∃ b ∈ H K 1, ∃ c ∈ H K 1, a*b*c ≠ 0 ∧
      ∀ h ∈ A.equations, ∃ L ∈ H K 2, h = a*b*c*L := by
  obtain ⟨g,hg,gn,div⟩ := factor A.equations inf_le_left low
  obtain ⟨x,y,z,hx,hy,hz,rfl⟩ := Hankel.split g hg gn
  exact ⟨_,hx,_,hy,_,hz,gn,div⟩

end System

end
end Length39.Hankel

namespace Length39.Hankel
open Matrix Module MMRank Projection44 Rank38 Square39 Moving39 High39 Polynomial
open Small.Forms
noncomputable section
variable {K : Type*} [Field K]
variable {B : Submodule K (Chart K)} {d e : RowMap K}

namespace System
variable (A : System B)

theorem overlap [IsAlgClosed K] (low : finrank K (H K 2 * A.equations) ≤ 5)
    (L : Submodule K (Chart K)) (sub : L ≤ B) (nz : L ≠ ⊥)
    (kill : ∀ u, good B u → ∀ C ∈ L, u ᵥ* C = 0) :
    ∃ u, good B u ∧ ∃ v : P3 K, (∃ C ∈ L, v ᵥ* C ≠ 0) ∧
      ∀ C ∈ L, ∃ C' ∈ B, v ᵥ* C = u ᵥ* C' := by
  by_contra no
  have force (u v : H K 2) (g : good B (A.φ u))
      (van : ∀ C : B, C.val ∈ L → ∀ q : H K 3, u.val*q.val ∈ A.equations →
        A.l (v.val*q.val) C = 0) (C : Chart K) (hc : C ∈ L) : A.φ v ᵥ* C = 0 := by
    by_contra non
    exact no ⟨_,g,_,⟨C,hc,non⟩,fun D hD => A.inside ⟨D,sub hD⟩ (van _ hD)⟩
  obtain ⟨a,ha,b,hb,c,hc,gn,div⟩ := A.common low
  have ab : a*b ∈ H K 2 := Small.Forms.mul (n:=1) (m:=1) ha hb
  have ac : a*c ∈ H K 2 := Small.Forms.mul (n:=1) (m:=1) ha hc
  have bc : b*c ∈ H K 2 := Small.Forms.mul (n:=1) (m:=1) hb hc
  obtain ⟨gab,dab⟩ := A.yields ab hc (left_ne_zero_of_mul gn) div
  have e₁ : a*c*b = a*b*c := by ring
  have e₂ : b*c*a = a*b*c := by ring
  have gac := (A.yields ac hb (left_ne_zero_of_mul (show a*c*b ≠ 0 by rwa [e₁]))
    (by rw [e₁];exact div)).1
  obtain ⟨gbc,dbc⟩ := A.yields bc ha (left_ne_zero_of_mul (show b*c*a ≠ 0 by rwa [e₂]))
    (by rw [e₂];exact div)
  have first (t : K[X]) (ht : t ∈ H K 1) (C : Chart K) (h : C ∈ L) :
      A.φ ⟨a*t,Small.Forms.mul (n:=1) (m:=1) ha ht⟩ ᵥ* C = 0 := by
    apply force _ _ gab _ C h
    intro Y hy q hq
    obtain ⟨w,hw,eq⟩ := dab q hq
    change A.l (a*t*q.val) Y = 0
    rw [eq,show a*t*(c*w) = a*c*(t*w) by ring]
    have z := A.read ⟨a*c,ac⟩ ⟨t*w,Small.Forms.mul (n:=1) (m:=2) ht hw⟩ Y
    rw [kill _ gac _ hy,map_zero] at z
    exact z
  apply nz
  apply eq_bot_iff.mpr
  intro C h
  have all (v : H K 2) : A.φ v ᵥ* C = 0 := by
    apply force _ _ gbc _ C h
    intro Y hy q hq
    obtain ⟨w,hw,eq⟩ := dbc q hq
    by_cases vn : v.val = 0
    · rw [vn,zero_mul,map_zero];rfl
    obtain ⟨x,hx,_,y,hy₁,xy⟩ := Small.Forms.split (n:=1) (m:=1) v.property vn
    have vxy : v.val = x*y := xy.symm
    rw [vxy,eq,show x*y*(a*w) = a*x*(y*w) by ring]
    have z := A.read ⟨a*x,Small.Forms.mul (n:=1) (m:=1) ha hx⟩
      ⟨y*w,Small.Forms.mul (n:=1) (m:=2) hy₁ hw⟩ Y
    rw [first x hx _ hy,map_zero] at z
    exact z
  change C = 0
  ext i j
  obtain ⟨v,hv⟩ := A.φ.surjective (Pi.single i 1)
  have z := all v
  rw [hv] at z
  simpa using congrFun z j

end System

end
end Length39.Hankel

namespace Length39.Hankel
open Matrix Module MMRank Projection44 Rank38 Square39 Moving39 High39 Polynomial
open Small.Forms
noncomputable section
variable {K : Type*} [Field K]
variable {B : Submodule K (Chart K)} {d e : RowMap K}

variable [IsAlgClosed K] (blk : Blocks d e) (reg : ∀ C ∈ B, Blocks.regular (d:=d) (e:=e) C)
include blk reg

theorem exists_good (big : 3 ≤ finrank K (prol B)) : ∃ u, good B u := by
  obtain ⟨φ,ψ,l,r,t,bound⟩ := model blk reg big
  let A : System B := ⟨φ,ψ,l,r,t⟩
  obtain ⟨a,ha,b,hb,c,hc,gn,div⟩ := A.common bound
  exact ⟨_,(A.yields (Small.Forms.mul (n:=1) (m:=1) ha hb) hc (left_ne_zero_of_mul gn) div).1⟩

theorem strip (L : Submodule K (V K)) (low : finrank K L ≤ 3) :
    finrank K (B ⊓ matricesInto (S:=Fin 3) L : Submodule K (Chart K)) ≤ finrank K L := by
  obtain ⟨φ,ψ,l,r,t⟩ := simple_model (B:=B ⊓ matricesInto (S:=Fin 3) L) blk
    (fun x h => reg x h.1)
  exact System.limit L low inf_le_right ⟨φ,ψ,l,r,t⟩

theorem overlap (big : 3 ≤ finrank K (prol B))
    (L : Submodule K (Chart K)) (sub : L ≤ B) (nz : L ≠ ⊥)
    (kill : ∀ u, good B u → ∀ C ∈ L, u ᵥ* C = 0) :
    ∃ u, good B u ∧ ∃ v : P3 K, (∃ C ∈ L, v ᵥ* C ≠ 0) ∧
      ∀ C ∈ L, ∃ C' ∈ B, v ᵥ* C = u ᵥ* C' := by
  obtain ⟨φ,ψ,l,r,t,bound⟩ := model blk reg big
  exact System.overlap ⟨φ,ψ,l,r,t⟩ bound L sub nz kill

end
end Length39.Hankel
#print axioms Length39.Hankel.exists_good
#print axioms Length39.Hankel.strip
#print axioms Length39.Hankel.overlap
