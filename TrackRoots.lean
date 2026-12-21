module

public import Track

@[expose] public section

/-! A polynomial vector of degree at least two which follows a
projective linear motion has a simultaneous zero. -/
namespace Rank39
open Matrix Module Projection44 MMRank
noncomputable section
variable {K I : Type*} [Field K] [Fintype I]

open Polynomial

variable {n m : ℕ} {f g : K → K} {a b : K} {S : Set K}

omit [Fintype I] in
theorem track.agree (hf : track n f a) (hg : track m g b)
    (hs : S.Infinite) (h : ∀ t ∈ S, f t = g t) : ∀ t, f t = g t := by
  obtain ⟨p,_,_,ep⟩ := hf
  obtain ⟨q,_,_,eq⟩ := hg
  have e := eq_of_infinite_eval_eq p q (hs.mono (by
    intro t ht
    exact (ep t).trans ((h t ht).trans (eq t).symm)))
  intro t
  rw [← ep,← eq,e]

omit [Fintype I] in
theorem track.lower (hf : track n f a) (hg : track m g b) (hm : m < n)
    (hs : S.Infinite) (h : ∀ t ∈ S, f t = g t) : a = 0 := by
  obtain ⟨p,_,ha,ep⟩ := hf
  obtain ⟨q,hq,_,eq⟩ := hg
  have e := eq_of_infinite_eval_eq p q (hs.mono (by
    intro t ht
    exact (ep t).trans ((h t ht).trans (eq t).symm)))
  rw [← ha,e,coeff_eq_zero_of_natDegree_lt (hq.trans_lt hm)]

omit [Fintype I] in
theorem linear_three (L : Three K →ₗ[K] K) (x : Three K) :
    L x = x 0*L ![1,0,0] + x 1*L ![0,1,0] + x 2*L ![0,0,1] := by
  have he : x = x 0 • ![1,0,0] + x 1 • ![0,1,0] + x 2 • ![0,0,1] := by
    funext i
    fin_cases i <;> simp
  conv_lhs => rw [he,map_add,map_add,map_smul,map_smul,map_smul]
  rfl

omit [Fintype I] in
theorem vectorTrack.form {F : K → Three K} {x : Three K} (hf : vectorTrack n F x)
    (L : Three K →ₗ[K] K) : track n (fun t => L (F t)) (L x) := by
  rw [linear_three L x]
  conv => arg 2; ext t; rw [linear_three L (F t)]
  exact (((hf 0).mul (track.constant _)).add
    ((hf 1).mul (track.constant _))).add ((hf 2).mul (track.constant _))

omit [Fintype I] in
theorem simplify_direction (u v : Three K) (hu : u ≠ 0) :
    ∃ (w : Three K) (L : Three K →ₗ[K] K), L u ≠ 0 ∧ L w = 0 ∧
      ∀ t : K, ∃ c : K, u + t • v = c • (u + t • w) := by
  by_cases h : u ∈ Submodule.span K {v}
  · obtain ⟨c,hc⟩ := Submodule.mem_span_singleton.mp h
    have cn : c ≠ 0 := fun he => hu (by rw [← hc,he,zero_smul])
    obtain ⟨L,hl,_⟩ := Submodule.exists_le_ker_of_notMem (show u ∉ (⊥ : Submodule K (Three K)) from hu)
    refine ⟨0,L,hl,map_zero L,?_⟩
    intro t
    refine ⟨1+t*c⁻¹,?_⟩
    rw [smul_zero,add_zero,add_smul,one_smul,mul_smul,← hc,inv_smul_smul₀ cn]
  obtain ⟨L,hl,hz⟩ := Submodule.exists_le_ker_of_notMem h
  exact ⟨v,L,hl,hz (Submodule.subset_span (Set.mem_singleton _)),fun t => ⟨1,(one_smul K _).symm⟩⟩

omit [Fintype I] in
theorem vectorTrack.has_root [IsAlgClosed K] {F : K → Three K} {x : Three K}
    (hf : vectorTrack n F x) (hn : 2 ≤ n) (hx : x ≠ 0)
    (u v : Three K) (hu : u ≠ 0) (hs : S.Infinite)
    (align : ∀ t ∈ S, ∃ c : K, F t = c • (u+t • v)) : ∃ t, F t = 0 := by
  obtain ⟨w,L,h1,h2,hw⟩ := simplify_direction u v hu
  have h (i : Fin 3) (t : K) (ht : t ∈ S) : F t i * L u = L (F t) * (u i+t*w i) := by
    obtain ⟨c,hc⟩ := align t ht
    obtain ⟨d,hd⟩ := hw t
    rw [hc,hd,map_smul,map_smul,map_add,map_smul,h2,smul_zero,add_zero]
    simp only [Pi.smul_apply,Pi.add_apply,smul_eq_mul]
    ring
  have form := hf.form L
  obtain ⟨p,_,_,hp⟩ := form
  have pos : 0 < p.natDegree := by
    by_contra! no
    have fixed (t : K) : L (F t) = p.coeff 0 := by
      refine (hp t).symm.trans ?_
      conv_lhs => rw [eq_C_of_natDegree_le_zero no,eval_C]
    apply hx
    funext i
    have e : x i * L u = 0 := ((hf i).mul (track.constant _)).lower
      ((track.constant (p.coeff 0)).mul (track.affine (u i) (w i))) (by omega) hs
      (fun t ht => (h i t ht).trans (by rw [fixed]))
    exact (mul_eq_zero.mp e).resolve_right h1
  obtain ⟨t,ht⟩ := Rank38.root_from_coeff p _ pos (by rw [coeff_natDegree]; exact leadingCoeff_ne_zero.mpr (by intro he; rw [he,natDegree_zero] at pos; omega))
  have z : L (F t) = 0 := (hp t).symm.trans ht
  refine ⟨t,?_⟩
  funext i
  have e := ((hf i).mul (track.constant (L u))).agree ((hf.form L).mul (track.affine (u i) (w i)))
    hs (h i) t
  rw [z,zero_mul] at e
  exact (mul_eq_zero.mp e).resolve_right h1

end
end Rank39
