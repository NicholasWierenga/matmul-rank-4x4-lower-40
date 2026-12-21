module

public import Columns39

@[expose] public section

/-! Polynomial dependence on one scalar and its highest coefficient. -/
namespace Rank39
open Matrix Module Projection44 MMRank
noncomputable section
variable {K I : Type*} [Field K] [Fintype I]

open Polynomial

def track (n : ℕ) (f : K → K) (a : K) : Prop :=
  ∃ p : K[X], p.natDegree ≤ n ∧ p.coeff n = a ∧ ∀ t, p.eval t = f t

def vectorTrack (n : ℕ) (f : K → Three K) (a : Three K) : Prop :=
  ∀ i, track n (fun t => f t i) (a i)

def matrixTrack (n : ℕ) (f : K → Square3 K) (a : Square3 K) : Prop :=
  ∀ i j, track n (fun t => f t i j) (a i j)

variable {n m : ℕ} {f g : K → K} {a b : K}

omit [Fintype I] in
theorem track.constant (a : K) : track 0 (fun _ => a) a :=
  ⟨C a,by simp,by simp,by simp⟩

omit [Fintype I] in
theorem track.affine (a b : K) : track 1 (fun t => a+t*b) b :=
  ⟨C a + X*C b, (natDegree_add_le _ _).trans
    (max_le (by simp) (by simpa using natDegree_mul_le (p := X) (q := C b))),by simp,by intro t; rw [eval_add,eval_C,eval_mul,eval_X,eval_C]⟩

omit [Fintype I] in
theorem track.add (hf : track n f a) (hg : track n g b) :
    track n (fun t => f t + g t) (a+b) := by
  obtain ⟨p,hp,ha,ep⟩ := hf
  obtain ⟨q,hq,hb,eq⟩ := hg
  exact ⟨p+q,(natDegree_add_le _ _).trans (max_le hp hq),by rw [coeff_add,ha,hb],
    by intro t; rw [eval_add,ep,eq]⟩

omit [Fintype I] in
theorem track.sub (hf : track n f a) (hg : track n g b) :
    track n (fun t => f t - g t) (a-b) := by
  obtain ⟨p,hp,ha,ep⟩ := hf
  obtain ⟨q,hq,hb,eq⟩ := hg
  exact ⟨p-q,(natDegree_sub_le _ _).trans (max_le hp hq),by rw [coeff_sub,ha,hb],
    by intro t; rw [eval_sub,ep,eq]⟩

omit [Fintype I] in
theorem track.mul (hf : track n f a) (hg : track m g b) :
    track (n+m) (fun t => f t * g t) (a*b) := by
  obtain ⟨p,hp,ha,ep⟩ := hf
  obtain ⟨q,hq,hb,eq⟩ := hg
  exact ⟨p*q,natDegree_mul_le_of_le hp hq,by rw [coeff_mul_add_eq_of_natDegree_le hp hq,ha,hb],
    by intro t; rw [eval_mul,ep,eq]⟩

omit [Fintype I] in
theorem track.divide (hf : track (n+1) f a) (r : K) (hr : f r = 0) :
    ∃ g, track n g a ∧ ∀ t, f t = (t-r) * g t := by
  obtain ⟨p,hp,ha,ep⟩ := hf
  obtain ⟨q,hq⟩ := dvd_iff_isRoot.mpr (show IsRoot p r from (ep r).trans hr)
  have hd : q.natDegree ≤ n := by
    by_cases h : q = 0
    · simp [h]
    rw [hq,natDegree_mul (X_sub_C_ne_zero r) h,natDegree_X_sub_C] at hp
    omega
  have he := coeff_mul_add_eq_of_natDegree_le (natDegree_X_sub_C r).le hd
  rw [← hq,add_comm 1,ha,coeff_sub,coeff_X_one,coeff_C_of_ne_zero one_ne_zero,sub_zero,one_mul] at he
  refine ⟨fun x => q.eval x,⟨q,hd,he.symm,fun _ => rfl⟩,?_⟩
  intro t
  rw [← ep,hq,eval_mul,eval_sub,eval_X,eval_C]

variable {A : Square3 K} {T : K → Square3 K}

omit [Fintype I] in
theorem matrixTrack.det (h : matrixTrack n T A) :
    track (n+n+n) (fun t => (T t).det) A.det := by
  simp only [det_fin_three]
  have r (i j k : Fin 3) := ((h 0 i).mul (h 1 j)).mul (h 2 k)
  have e1 := (r 0 1 2).sub (r 0 2 1)
  have e2 := (e1.sub (r 1 0 2)).add (r 1 2 0)
  exact (e2.add (r 2 0 1)).sub (r 2 1 0)

omit [Fintype I] in
theorem matrixTrack.mulVec (h : matrixTrack n T A) (u : Three K) :
    vectorTrack n (fun t => T t *ᵥ u) (A *ᵥ u) := by
  intro i
  simp only [Matrix.mulVec,dotProduct,Fin.sum_univ_three]
  exact ((h i 0).mul (track.constant _) |>.add
    ((h i 1).mul (track.constant _))).add ((h i 2).mul (track.constant _))

omit [Fintype I] in
theorem matrixTrack.mulRight (h : matrixTrack n T A) (B : Square3 K) :
    matrixTrack n (fun t => T t * B) (A*B) := by
  intro i j
  simp only [Matrix.mul_apply,Fin.sum_univ_three]
  exact ((h i 0).mul (track.constant _) |>.add
    ((h i 1).mul (track.constant _))).add ((h i 2).mul (track.constant _))

omit [Fintype I] in
theorem matrixTrack.divide (h : matrixTrack (n+1) T A) (r : K) (hr : T r = 0) :
    ∃ T' : K → Square3 K, matrixTrack n T' A ∧ ∀ t, T t = (t-r) • T' t := by
  choose G hG e using fun i j => (h i j).divide r (by simp [hr])
  exact ⟨fun t => Matrix.of (fun i j => G i j t),hG,fun t => Matrix.ext fun i j => e i j t⟩

end
end Rank39
