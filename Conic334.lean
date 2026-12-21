module

public import Ratio334

@[expose] public section

/-! An elementary description of the conic pencil. We only need
that nonsingular members contain no line, and that the numerator has
a double zero at the intersection of its two component lines. -/
namespace Rank334
open Matrix Module
noncomputable section
variable {K : Type*} [Field K] [Infinite K]

theorem linear_coeff (a b : K) (h : ∀ t : K, t ≠ 0 → a + t*b = 0) :
    a = 0 ∧ b = 0 := by
  classical
  obtain ⟨t,ht⟩ := Infinite.exists_notMem_finset ({0,1} : Finset K)
  simp only [Finset.mem_insert,Finset.mem_singleton,not_or] at ht
  have h0 := h 1 one_ne_zero
  have hb : (t-1)*b = 0 := by linear_combination h t ht.1 - h0
  have z := (mul_eq_zero.mp hb).resolve_left (sub_ne_zero.mpr ht.2)
  rw [z,mul_zero,add_zero] at h0
  exact ⟨h0,z⟩

omit [Infinite K] in
theorem conic_polar (a b c x y z : K)
    (an : a ≠ 0) (bn : b ≠ 0) (cn : c ≠ 0) (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c)
    (Q : z*(x-y)*(b*(a-c)) - y*(x-z)*(c*(a-b)) = 0)
    (L : b*(a-b)*(a*z-c*x) - c*(a-c)*(a*y-b*x) = 0) :
    a*y = b*x ∧ a*z = c*x := by
  have h : a*(c-b)*(a*y-b*x)*(a*z-c*x) = 0 := by
    linear_combination a^2 * Q - a*x * L
  have ne := mul_ne_zero an (sub_ne_zero.mpr bc.symm)
  rw [mul_assoc,mul_eq_zero] at h
  rcases mul_eq_zero.mp (h.resolve_left ne) with e|e
  · rw [e,mul_zero,sub_zero] at L
    exact ⟨sub_eq_zero.mp e,sub_eq_zero.mp ((mul_eq_zero.mp L).resolve_left
      (mul_ne_zero bn (sub_ne_zero.mpr ab)))⟩
  rw [e,mul_zero,zero_sub,neg_eq_zero] at L
  exact ⟨sub_eq_zero.mp ((mul_eq_zero.mp L).resolve_left
    (mul_ne_zero cn (sub_ne_zero.mpr ac))),sub_eq_zero.mp e⟩

theorem conic_line (v w : Fin 4 → K) (inj : Function.Injective v) (v3 : v 3 = 0) (w3 : w 3 = 0)
    (h : ∀ t : K, topRatio (v + t • w) * botRatio v = botRatio (v + t • w) * topRatio v) :
    w ∈ Submodule.span K {v} := by
  let a := v 0
  let b := v 1
  let c := v 2
  let x := w 0
  let y := w 1
  let z := w 2
  have n (i : Fin 4) (hi : i ≠ 3) : v i ≠ 0 := fun e => hi (inj (e.trans v3.symm))
  have an : a ≠ 0 := n 0 (by decide)
  obtain ⟨L,Q⟩ := linear_coeff
    (b*(a-b)*(a*z-c*x) - c*(a-c)*(a*y-b*x))
    (z*(x-y)*(b*(a-c)) - y*(x-z)*(c*(a-b))) (by
      intro t tn
      apply mul_left_cancel₀ tn
      rw [mul_zero]
      have e := h t
      simp only [topRatio,botRatio,Pi.add_apply,Pi.smul_apply,smul_eq_mul] at e
      unfold a b c x y z
      linear_combination e)
  obtain ⟨ey,ez⟩ := conic_polar a b c x y z an (n 1 (by decide)) (n 2 (by decide))
    (inj.ne (by decide)) (inj.ne (by decide)) (inj.ne (by decide)) Q L
  apply Submodule.mem_span_singleton.mpr
  refine ⟨x / a,?_⟩
  funext r
  rw [Pi.smul_apply,smul_eq_mul,div_mul_eq_mul_div,div_eq_iff an,mul_comm,mul_comm _ a]
  fin_cases r
  · rfl
  · exact ey.symm
  · exact ez.symm
  change v 3 * x = a * w 3
  rw [v3,w3,zero_mul,mul_zero]

theorem ratio_limit (u v : Fin 4 → K) (a b : K)
    (h : ∀ t : K, a * botRatio (u + t • v) = b * topRatio (u + t • v)) :
    a * botRatio v = b * topRatio v := by
  have e0 := h 0
  simp only [zero_smul,add_zero,botRatio,topRatio] at e0
  apply sub_eq_zero.mp
  refine (linear_coeff (a*(u 1*(v 0-v 2)+v 1*(u 0-u 2)) -
    b*(u 2*(v 0-v 1)+v 2*(u 0-u 1))) _ ?_).2
  intro t ht
  apply mul_left_cancel₀ ht
  rw [mul_zero]
  have et := h t
  simp only [topRatio,botRatio,Pi.add_apply,Pi.smul_apply,smul_eq_mul] at et ⊢
  linear_combination et - e0

theorem corner_zero (u v x y : Fin 4 → K)
    (h1 : x 0 = x 1) (h2 : x 2 = 0) (h0 : x 0 ≠ 0)
    (yn : y 0 ≠ y 1)
    (ab : topRatio u * botRatio y = botRatio u * topRatio y)
    (h : ∀ t : K, topRatio (x + t • u) * botRatio (v + t • y) =
      botRatio (x + t • u) * topRatio (v + t • y)) :
    v 2 = 0 := by
  by_contra v2
  have e0 := h 0
  rw [zero_smul,zero_smul,add_zero,add_zero,topRatio,topRatio,botRatio,botRatio,← h1,h2,
    zero_mul,zero_mul,sub_zero] at e0
  have v01 := sub_eq_zero.mp ((mul_eq_zero.mp ((mul_eq_zero.mp e0.symm).resolve_left
    (mul_ne_zero h0 h0))).resolve_left v2)
  have l (t : K) (tn : t ≠ 0) :
      t * topRatio u * botRatio (v + t • y) =
      botRatio (x + t • u) * ((v 2 + t*y 2) * (y 0 - y 1)) := by
    apply mul_left_cancel₀ tn
    have e := h t
    simp only [topRatio,Pi.add_apply,Pi.smul_apply,smul_eq_mul,h2,← h1,← v01,zero_add] at e ⊢
    linear_combination e
  let A := topRatio u
  let D := y 0 - y 1
  have z : x 0 * x 0 * (v 2 * D) = 0 := by
    let B := x 0*x 0*(y 2*D) + x 0*(u 1+(u 0-u 2))*(v 2*D) - A*botRatio v
    let C := x 0*(u 1+(u 0-u 2))*(y 2*D) + botRatio u*(v 2*D) -
      A*(v 1*(y 0-y 2)+y 1*(v 0-v 2))
    have E (t : K) (tn : t ≠ 0) : x 0*x 0*(v 2*D) + t*B + t^2*C = 0 := by
      have et := l t tn
      simp only [B,C,A,D,botRatio,Pi.add_apply,Pi.smul_apply,smul_eq_mul,h2,← h1,topRatio] at et ab ⊢
      linear_combination -et + t^3 * ab
    have all (t : K) : t ≠ 0 → (t-1) * (B + C + t*C) = 0 := by
      intro tn
      linear_combination E t tn - E 1 one_ne_zero
    classical
    obtain ⟨p,hp⟩ := Infinite.exists_notMem_finset ({0,1} : Finset K)
    obtain ⟨q,hq⟩ := Infinite.exists_notMem_finset ({0,1,p} : Finset K)
    simp only [Finset.mem_insert,Finset.mem_singleton,not_or] at hp hq
    have ep := (mul_eq_zero.mp (all p hp.1)).resolve_left (sub_ne_zero.mpr hp.2)
    have eq := (mul_eq_zero.mp (all q hq.1)).resolve_left (sub_ne_zero.mpr hq.2.1)
    have H : C = 0 := by
      apply (mul_eq_zero.mp (show (q-p)*C = 0 by linear_combination eq - ep)).resolve_left
      exact sub_ne_zero.mpr hq.2.2
    have G : B = 0 := by simpa [H] using ep
    simpa [G,H] using E 1 one_ne_zero
  exact mul_ne_zero (mul_ne_zero h0 h0) (mul_ne_zero v2 (sub_ne_zero.mpr yn)) z

end
end Rank334

#print axioms Rank334.conic_line
