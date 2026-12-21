module

public import Rank38

@[expose] public section

/-! Column maps and projective frames of a conic. -/
namespace Rank39
open Matrix Module Projection44 MMRank
noncomputable section
variable {K I : Type*} [Field K] [Fintype I]


abbrev Three (R : Type*) := Fin 3 → R
abbrev Square3 (R : Type*) := Matrix (Fin 3) (Fin 3) R

section
variable {R : Type*}

def cols (x y z : Three R) : Square3 R := Matrix.of fun i j => ![x i,y i,z i] j

variable [CommRing R]

def quad (t : R) : Three R := ![1,t,t^2]

theorem det_quad (x y z : R) : (cols (quad x) (quad y) (quad z)).det =
    (y-x)*(z-x)*(z-y) := by
  simp [det_fin_three,cols,quad]
  ring

theorem cols_map (A : Square3 R) (x y z : Three R) :
    cols (A *ᵥ x) (A *ᵥ y) (A *ᵥ z) = A * cols x y z := by
  ext i j
  fin_cases j <;> simp [Matrix.mul_apply,Matrix.mulVec,dotProduct,cols]

theorem cols_scale (x y z : Three R) (a b c : R) :
    cols (a • x) (b • y) (c • z) = cols x y z * Matrix.diagonal ![a,b,c] := by
  ext i j
  fin_cases j <;> simp [cols,Matrix.mul_diagonal,mul_comm]

theorem cols_weight (x y z : Three R) (a b c : R) :
    (cols (a • x) (b • y) (c • z)).det = (cols x y z).det * (a*b*c) := by
  rw [cols_scale,det_mul,det_diagonal]
  simp [Fin.prod_univ_three,mul_assoc]

theorem cols_mul (x y z : Three R) (w : Three R) :
    cols x y z *ᵥ w = w 0 • x + w 1 • y + w 2 • z := by
  funext i
  simp [Matrix.mulVec,dotProduct,Fin.sum_univ_three,cols,mul_comm]

theorem cols_add (x y z x' y' z' : Three R) :
    cols (x+x') (y+y') (z+z') = cols x y z + cols x' y' z' := by
  ext i j
  fin_cases j <;> simp [cols]

end

def triples (u : I → Three K) : Prop :=
  ∀ i j k, i ≠ j → i ≠ k → j ≠ k → (cols (u i) (u j) (u k)).det ≠ 0

def onConic (u : I → Three K) (t : I → K) : Prop :=
  ∃ A : Square3 K, A.det ≠ 0 ∧ ∀ i, ∃ r : K, r ≠ 0 ∧ u i = r • (A *ᵥ quad (t i))

omit [Fintype I] in
theorem triples_of_conic (u : I → Three K) (t : I → K) (ht : Function.Injective t)
    (h : onConic u t) : triples u := by
  obtain ⟨A,hn,ha⟩ := h
  intro i j k hij hik hjk
  obtain ⟨a,ha0,ea⟩ := ha i
  obtain ⟨b,hb0,eb⟩ := ha j
  obtain ⟨c,hc0,ec⟩ := ha k
  rw [ea,eb,ec,cols_weight,cols_map,det_mul,det_quad]
  exact mul_ne_zero (mul_ne_zero hn (mul_ne_zero
    (mul_ne_zero (sub_ne_zero.mpr (ht.ne hij.symm)) (sub_ne_zero.mpr (ht.ne hik.symm)))
    (sub_ne_zero.mpr (ht.ne hjk.symm)))) (mul_ne_zero (mul_ne_zero ha0 hb0) hc0)

end
end Rank39
