module

public import FourDone344
public import SixDone344

@[expose] public section

/-! Exact multiplication of a three-by-four and a four-by-four matrix
requires at least 33 products over any field of characteristic zero. -/
namespace Rect33
open Matrix Module MMRank Projection44 Rank344 Rank39
noncomputable section
open scoped Classical
variable {K I : Type*} [Field K] [Fintype I] [CharZero K]

theorem exclude32 [IsAlgClosed K] (a : Rect K I) (hr : Fintype.card I = 32)
    (hn : a.toCoefficients.NonzeroTerms) : False := by
  obtain ⟨p,hp,four⟩ := Low.Four.avoid_four a hn
  obtain ⟨q,hq,six⟩ := Low.Six.avoid_six a hr hn
  let L := fun j : I × I × Fin 4 => twoColumns a j.1 j.2.1 (Pi.single j.2.2 1)
  obtain ⟨t,ht,avoid⟩ := Low.Four.Gen.all (fun j => Low.Four.Gen.avoid (L j))
  obtain ⟨y,hy,c,w,_,cases⟩ := Low.window_cases a hr hn (p*q*t)
    (mul_ne_zero (mul_ne_zero hp hq) ht)
  rw [map_mul,mul_ne_zero_iff,map_mul,mul_ne_zero_iff] at hy
  have safe : initialSafe a y := by
    intro i j k h
    have eq : twoColumns a i j (Pi.single k 1) = ⊤ := avoid y hy.2 (i,j,k) h
    have cap := two_size a i j (Pi.single k 1)
    rw [eq,finrank_top,show finrank K (V K) = 4 by simp [V]] at cap
    omega
  rcases cases with ⟨hz,_,he⟩|⟨hz,hd,he⟩
  · exact four y hy.1.1 safe c ⟨w,hz,he,hr⟩
  exact six y hy.1.2 c ⟨w,hz,hd,he⟩

theorem rectangular_bound (a : Rect K I) : 33 ≤ Fintype.card I :=
  a.length_gt_of_no_normalized_algClosure (by decide) (by decide) 32
    (fun b h => exclude32 b (Fintype.card_fin 32) h.nonzero_terms)

omit [Fintype I] in
theorem rectangular_three : RectBound K 3 33 := by
  intro n b
  simpa only [Fintype.card_fin] using rectangular_bound b.rotate

theorem rectangular_length_ge_33
    (left : I → (Matrix (Fin 3) (Fin 4) K →ₗ[K] K))
    (right : I → (Matrix (Fin 4) (Fin 4) K →ₗ[K] K))
    (out : I → Matrix (Fin 3) (Fin 4) K)
    (h : ∀ A B, A * B = ∑ i, (left i A * right i B) • out i) :
    33 ≤ Fintype.card I := by
  obtain ⟨b⟩ := Rank344.from_linear_forms left right out h
  exact rectangular_bound b.rotate.rotate
end
end Rect33

#print axioms Rect33.exclude32
#print axioms Rect33.rectangular_bound
#print axioms Rect33.rectangular_three
#print axioms Rect33.rectangular_length_ge_33

