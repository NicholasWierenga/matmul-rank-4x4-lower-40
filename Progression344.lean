module

public import Shift344

@[expose] public section

/-! A six-space times a pencil with minimal growth admits a
single six-term progression basis. Every surviving position reads
it as a geometric progression. -/
namespace Rect33.Two
open Matrix Module MMRank Projection44 Rank344 Rank39
noncomputable section
open scoped Classical
variable {K I : Type*} [Field K] [Fintype I]

variable {X Y : Code K I} {p s l : Reader K I}
abbrev Sequence (K I : Type*) := ℕ → I → K

def Spans (X : Code K I) (r : Sequence K I) :=
  Submodule.span K (r '' Set.Iio 6) = X

def Moments (r : Sequence K I) (p : Reader K I) (t : K) :=
  p (r 0) ≠ 0 ∧ ∀ j : ℕ, j < 6 → p (r j) = p (r 0) * t^j

def mulInto (X : Code K I) (y : Y) : X →ₗ[K] (X*Y) :=
  ((LinearMap.mulRight K y.val).domRestrict X).codRestrict (X*Y)
    (fun x => Submodule.mul_mem_mul x.property y.property)

theorem progression [IsAlgClosed K] (c : Critical X Y) (dx : finrank K X = 6)
    (dy : finrank K Y = 2) (y₀ : Y) (yn : y₀ ≠ 0) :
    ∃ (r : Sequence K I) (y₁ : Y), Spans X r ∧
      ∀ j, j < 5 → r (j+1) * y₀.val = r j * y₁.val := by
  have out : ¬(⊤ : Submodule K Y) ≤ Submodule.span K {y₀} := by
    intro h
    have d := Submodule.finrank_mono h
    rw [finrank_top,dy,finrank_span_singleton yn] at d
    omega
  obtain ⟨y₁,_,no⟩ := Set.not_subset.mp out
  have inj : Function.Injective (mulInto X y₀) := by
    apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    intro x h
    exact Subtype.ext ((c.nz _ x.property _ y₀.property (congrArg Subtype.val h)).resolve_right
      (fun e => yn (Subtype.ext e)))
  have nz (x : X) (xn : x ≠ 0) (k : K) :
      mulInto X y₁ x ≠ k • mulInto X y₀ x := by
    intro e
    have eq : x.val * y₁.val = k • (x.val * y₀.val) := congrArg Subtype.val e
    have zero : x.val * (y₁.val - k • y₀.val) = 0 := by
      rw [mul_sub,mul_smul_comm,eq,sub_self]
    have z := (c.nz _ x.property _ (Y.sub_mem y₁.property (Y.smul_mem k y₀.property))
      zero).resolve_left (fun h => xn (Subtype.ext h))
    exact no (Submodule.mem_span_singleton.mpr ⟨k,Subtype.ext (sub_eq_zero.mp z).symm⟩)
  have de : finrank K (X*Y) = 7 := by have := c.dim;omega
  obtain ⟨r,span,step⟩ := chain _ _ dx de inj nz
  refine ⟨fun j => (r j).val,y₁,?_,fun j hj => congrArg Subtype.val (step j hj)⟩
  have he := congrArg (Submodule.map X.subtype) span
  rw [Submodule.map_span,Set.image_image,Submodule.map_top,Submodule.range_subtype] at he
  exact he

omit [Fintype I] in
theorem term_mem {r : Sequence K I} (h : Spans X r) (j : ℕ) (hj : j < 6) : r j ∈ X := by
  rw [← h]
  exact Submodule.subset_span ⟨j,hj,rfl⟩

omit [Fintype I] in
theorem moments {r : Sequence K I} (h : Spans X r)
    (y₀ y₁ : Y) (step : ∀ j, j < 5 → r (j+1) * y₀.val = r j * y₁.val)
    (e : Position X Y p s l) (ne : s y₀.val ≠ 0) :
    Moments r p (s y₁.val / s y₀.val) := by
  have eq (j : ℕ) (hj : j < 6) :
      p (r j) = p (r 0) * (s y₁.val / s y₀.val) ^ j := by
    induction j with
    | zero => simp
    | succ j ih =>
      have ev := congrArg l (step j (by omega))
      rw [e.eval _ (term_mem h _ hj) _ y₀.property,
        e.eval _ (term_mem h j (by omega)) _ y₁.property,ih (by omega)] at ev
      rw [pow_succ,← mul_assoc,← mul_div_assoc,eq_div_iff ne]
      exact ev
  refine ⟨?_,eq⟩
  intro z
  have sub : X ≤ p.ker := by
    rw [← h]
    apply Submodule.span_le.mpr
    rintro _ ⟨j,hj,rfl⟩
    change p (r j) = 0
    rw [eq _ hj,z,zero_mul]
  obtain ⟨x,hx,non⟩ := e.left
  exact non (sub hx)

end
end Rect33.Two

#print axioms Rect33.Two.progression
#print axioms Rect33.Two.moments

