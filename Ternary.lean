module

public import Rank37
public import Mathlib.Tactic.FinCases

@[expose] public section

/-! A pencil of ternary quadratic forms contains a split form.
The discriminant and the factorization test work in characteristic two. -/
namespace Rank38
open Projection44 Matrix Module Polynomial
noncomputable section

variable {K : Type*} [Field K]
abbrev Quad (K : Type*) := Fin 6 → K

def delta {R : Type*} [CommRing R] (p : Quad R) : R :=
  4 * (p 0*p 1*p 2) - p 0*p 5*p 5 - p 1*p 4*p 4 - p 2*p 3*p 3 + p 3*p 4*p 5

def pair (x y : P3 K) : Quad K :=
  ![x 0*y 0,x 1*y 1,x 2*y 2,x 0*y 1+x 1*y 0,x 0*y 2+x 2*y 0,x 1*y 2+x 2*y 1]

theorem root_from_coeff [IsAlgClosed K] (p : K[X]) (i : ℕ) (hi : 0 < i)
    (hn : p.coeff i ≠ 0) : ∃ x, p.eval x = 0 := by
  apply IsAlgClosed.exists_root p
  intro h
  apply hn
  apply coeff_eq_zero_of_natDegree_lt
  rw [natDegree, h]
  exact hi

theorem roots2 [IsAlgClosed K] (s p : K) : ∃ u v, u+v=s ∧ u*v=p := by
  let f : K[X] := X^2 - C s*X + C p
  have h : f.coeff 2 ≠ 0 := by simp [f,coeff_X_pow]
  obtain ⟨u,hu⟩ := root_from_coeff f 2 (by decide) h
  simp [f] at hu
  exact ⟨u,s-u,by ring,by linear_combination -hu⟩

theorem split_first [IsAlgClosed K] (p : Quad K) (ha : p 0 ≠ 0) (h : delta p = 0) :
    ∃ x y, pair x y = p := by
  obtain ⟨u,v,h1,h2⟩ := roots2 (p 3 / p 0) (p 1 / p 0)
  obtain ⟨w,s,h3,h4⟩ := roots2 (p 4 / p 0) (p 2 / p 0)
  have hd : p 3 = (u+v)*p 0 := ((eq_div_iff ha).mp h1).symm
  have hb : p 1 = (u*v)*p 0 := ((eq_div_iff ha).mp h2).symm
  have he : p 4 = (w+s)*p 0 := ((eq_div_iff ha).mp h3).symm
  have hc : p 2 = (w*s)*p 0 := ((eq_div_iff ha).mp h4).symm
  unfold delta at h
  rw [hd,hb,he,hc] at h
  have hz : (p 5-p 0*(u*s+v*w)) * (p 5-p 0*(u*w+v*s)) = 0 := by
    apply mul_left_cancel₀ ha
    linear_combination -h
  rcases mul_eq_zero.mp hz with hx|hx
  · refine ⟨![1,u,w],![p 0,p 0*v,p 0*s],?_⟩
    funext i
    fin_cases i <;> simp [pair,hb,hc,hd,he,sub_eq_zero.mp hx] <;> ring
  · refine ⟨![1,u,s],![p 0,p 0*v,p 0*w],?_⟩
    funext i
    fin_cases i <;> simp [pair,hb,hc,hd,he,sub_eq_zero.mp hx] <;> ring

def perm (p : Quad K) : Quad K := ![p 1,p 2,p 0,p 5,p 3,p 4]

theorem delta_perm (p : Quad K) : delta (perm p) = delta p := by
  simp [delta,perm]
  ring

theorem unperm (p : Quad K) (hp : ∃ x y, pair x y = perm p) :
    ∃ x y, pair x y = p := by
  obtain ⟨x,y,h⟩ := hp
  have ht : pair ![x 2,x 0,x 1] ![y 2,y 0,y 1] = perm (perm (pair x y)) := by
    funext i
    fin_cases i <;> simp [perm,pair,add_comm]
  refine ⟨_,_,ht.trans ?_⟩
  rw [h]
  funext i
  fin_cases i <;> simp [perm]

theorem split_form [IsAlgClosed K] (p : Quad K) (hd : delta p = 0) :
    ∃ x y, pair x y = p := by
  by_cases h0 : p 0 = 0
  · by_cases h1 : p 1 = 0
    · by_cases h2 : p 2 = 0
      · simp only [delta,h0,h1,h2,zero_mul,mul_zero,sub_zero,zero_add] at hd
        rcases mul_eq_zero.mp hd with ha|ha
        · rcases mul_eq_zero.mp ha with hx|hx
          · refine ⟨![p 4,p 5,0],![0,0,1],?_⟩
            funext i
            fin_cases i <;> simp [pair,hx,h0,h1,h2]
          · refine ⟨![p 3,0,p 5],![0,1,0],?_⟩
            funext i
            fin_cases i <;> simp [pair,hx,h0,h1,h2]
        · refine ⟨![0,p 3,p 4],![1,0,0],?_⟩
          funext i
          fin_cases i <;> simp [pair,ha,h0,h1,h2]
      · exact unperm _ (unperm _ (split_first _ h2 (by rw [delta_perm,delta_perm,hd])))
    · exact unperm _ (split_first _ h1 (by rw [delta_perm,hd]))
  · exact split_first p h0 hd

def linearPoly (x y : K) : K[X] := C x * X + C y

theorem leading_three (a b c d e f : K) :
    (linearPoly a b * linearPoly c d * linearPoly e f).coeff 3 = a*c*e := by
  have low (x y : K) : (linearPoly x y).natDegree ≤ 1 := by
    apply natDegree_add_le_of_degree_le
    · exact natDegree_mul_le.trans (by simp)
    · simp
  have h : (linearPoly a b * linearPoly c d).natDegree ≤ 2 :=
    natDegree_mul_le.trans (Nat.add_le_add (low _ _) (low _ _))
  rw [show 3 = 2+1 by rfl,coeff_mul_add_eq_of_natDegree_le h (low e f),
    show 2 = 1+1 by rfl,coeff_mul_add_eq_of_natDegree_le (low a b) (low c d)]
  simp [linearPoly,coeff_C]

theorem delta_pencil [IsAlgClosed K] (p q : Quad K) (hp : delta p ≠ 0) :
    ∃ t : K, delta (t • p + q) = 0 := by
  let f := delta (fun i => linearPoly (p i) (q i))
  have h : f.coeff 3 ≠ 0 := by
    have eq : f.coeff 3 = delta p := by
      simp only [f,delta,coeff_add,coeff_sub,leading_three]
      rw [← Polynomial.C_ofNat 4,coeff_C_mul,leading_three]
    exact eq.symm ▸ hp
  obtain ⟨t,ht⟩ := root_from_coeff f 3 (by decide) h
  refine ⟨t,?_⟩
  simpa only [f,delta,linearPoly,eval_add,eval_sub,eval_mul,eval_ofNat,eval_C,eval_X,
    Pi.add_apply,Pi.smul_apply,smul_eq_mul,mul_comm] using ht

theorem split_in_ker [IsAlgClosed K] (A : Quad K →ₗ[K] V K) :
    ∃ x y : P3 K, pair x y ≠ 0 ∧ A (pair x y) = 0 := by
  have dim : 2 ≤ finrank K A.ker := by
    have h := A.finrank_range_add_finrank_ker
    have le := A.range.finrank_le
    simp only [Module.finrank_fintype_fun_eq_card,Fintype.card_fin] at h le
    omega
  have hn : A.ker ≠ ⊥ := Submodule.one_le_finrank_iff.mp (by omega)
  obtain ⟨p,hp,hp0⟩ := A.ker.ne_bot_iff.mp hn
  have ex : ∃ w ∈ A.ker, w ≠ 0 ∧ delta w = 0 := by
    by_cases h : delta p = 0
    · exact ⟨p,hp,hp0,h⟩
    have nsub : ¬ A.ker ≤ Submodule.span K {p} := by
      intro hsub
      have hle := Submodule.finrank_mono hsub
      rw [finrank_span_singleton hp0] at hle
      omega
    obtain ⟨q,hq,hqp⟩ := Set.not_subset.mp nsub
    obtain ⟨t,ht⟩ := delta_pencil p q h
    refine ⟨_,A.ker.add_mem (A.ker.smul_mem t hp) hq,?_,ht⟩
    intro e
    apply hqp
    rw [eq_neg_of_add_eq_zero_left ((add_comm q (t • p)).trans e)]
    exact Submodule.neg_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton p)))
  obtain ⟨w,hw,hnw,hΔ⟩ := ex
  obtain ⟨x,y,rfl⟩ := split_form w hΔ
  exact ⟨x,y,hnw,hw⟩

theorem symmetric_zero [IsAlgClosed K] (Y : P3 K →ₗ[K] P3 K →ₗ[K] V K)
    (sym : ∀ x y, Y x y = Y y x) :
    ∃ x y : P3 K, x ≠ 0 ∧ y ≠ 0 ∧ Y x y = 0 := by
  let e : Fin 3 → P3 K := fun i j => if i = j then 1 else 0
  let A : Quad K →ₗ[K] V K := Fintype.linearCombination K
    ![Y (e 0) (e 0),Y (e 1) (e 1),Y (e 2) (e 2),
      Y (e 0) (e 1),Y (e 0) (e 2),Y (e 1) (e 2)]
  have expand (x y : P3 K) : Y x y = A (pair x y) := by
    have hx : Y x = ∑ i, x i • Y (e i) := LinearMap.pi_apply_eq_sum_univ Y x
    have hy (i : Fin 3) : Y (e i) y = ∑ j, y j • Y (e i) (e j) :=
      LinearMap.pi_apply_eq_sum_univ _ y
    rw [hx,LinearMap.sum_apply]
    funext q
    simp only [LinearMap.smul_apply,hy,A,Fintype.linearCombination_apply,Finset.sum_apply,
      Pi.smul_apply,smul_eq_mul]
    simp [Fin.sum_univ_succ,pair,sym (e 1) (e 0),sym (e 2) (e 0),sym (e 2) (e 1)]
    ring
  obtain ⟨x,y,hxy,he⟩ := split_in_ker A
  refine ⟨x,y,?_,?_,(expand x y).trans he⟩
  · intro h
    apply hxy
    funext i
    fin_cases i <;> simp [pair,h]
  · intro h
    apply hxy
    funext i
    fin_cases i <;> simp [pair,h]

end
end Rank38
