module

public import Mobius
public import Homogeneous11

@[expose] public section

/-! The projective comparison on 23 labels gives an identity
valid at every parameter, including exceptional labels. -/
namespace Rank39
open Polynomial Module
noncomputable section
variable {K I : Type*} [Field K] [Fintype I]

variable (t s : I → K) (w : I → K) (H : Submodule K K[X]) (p q : K[X])


structure Common : Prop where
  ht : Function.Injective t
  hs : Function.Injective s
  card : Fintype.card I = 31
  bound : H ≤ degreeLT K 12
  dim : 8 ≤ finrank K H
  weight : ∀ i, w i ≠ 0
  convert : ∀ f ∈ H, ∃ g : K[X], g.natDegree ≤ 11 ∧ ∀ i, g.eval (s i) = w i * f.eval (t i)
  separate : ∀ i j, i ≠ j → ∃ f ∈ H, f.eval (t i) = 0 ∧ f.eval (t j) ≠ 0

structure Change : Prop where
  dp : p.natDegree ≤ 1
  dq : q.natDegree ≤ 1
  cop : IsCoprime p q
  qn : q ≠ 0
  few : (bad t s p q).ncard ≤ 8

variable (c : Common t s w H) (a : Change t s p q)
include c

theorem common_samples : Samples t s :=
  make_samples t s c.ht c.hs c.card H c.bound c.dim w c.weight c.convert

theorem match_exists (g : Samples s t) : ∃ p q, Change t s p q := by
  have h := common_samples t s w H c
  obtain ⟨p,q,f⟩ := start_fit t s h
  obtain ⟨u,v,r⟩ := start_fit s t g
  obtain ⟨hp,hq⟩ := mobius_degree _ _ _ _ _ _ h g f r
  exact ⟨p,q,hp,hq,f.cop,f.qn,mobius_count _ _ _ _ _ _ h g f r⟩

theorem eval_at (j : I) : ∃ g ∈ H, g.eval (t j) ≠ 0 := by
  have hcard : 1 < (Set.univ : Set I).ncard := by
    rw [Set.ncard_univ,Nat.card_eq_fintype_card,c.card]; decide
  obtain ⟨i,_,hn⟩ := Set.exists_ne_of_one_lt_ncard hcard j
  obtain ⟨g,hg,_,he⟩ := c.separate i j hn
  exact ⟨g,hg,he⟩

include a

theorem common_cross {f g u v : K[X]} (hf : f ∈ H) (hu : u.natDegree ≤ 11)
    (hfu : ∀ i, u.eval (s i) = w i * f.eval (t i)) (hg : g ∈ H) (hv : v.natDegree ≤ 11)
    (hgv : ∀ i, v.eval (s i) = w i * g.eval (t i)) :
    atRatio f p q * v = atRatio g p q * u := by
  have h := Set.ncard_compl_add_ncard (bad t s p q)
  rw [Nat.card_eq_fintype_card,c.card] at h
  have h8 := a.few
  apply interpolate s c.hs _ _ (bad t s p q)ᶜ
  · exact (natDegree_mul_le_of_le (ratio_degree _ _ _ a.dp a.dq) hv).trans_lt (by omega)
  · exact (natDegree_mul_le_of_le (ratio_degree _ _ _ a.dp a.dq) hu).trans_lt (by omega)
  · intro i hi
    have he := fit_value t s p q i hi
    have h1 := polynomial_lt (by decide) (c.bound hf)
    have h2 := polynomial_lt (by decide) (c.bound hg)
    rw [eval_mul,eval_mul,hgv,hfu,ratio_eval f _ _ (by omega) _ _ he,ratio_eval g _ _ (by omega) _ _ he]
    ring

theorem transfer_root (f : K[X]) (hf : f ∈ H) (i : I) (h : f.eval (t i) = 0) :
    (atRatio f p q).eval (s i) = 0 := by
  obtain ⟨g,hg,hn⟩ := eval_at t s w H c i
  obtain ⟨u,hu,hfu⟩ := c.convert f hf
  obtain ⟨v,hv,hgv⟩ := c.convert g hg
  have e := congrArg (eval (s i)) (common_cross t s w H p q c a hf hu hfu hg hv hgv)
  rw [eval_mul,eval_mul,hfu,hgv,h,mul_zero,mul_zero] at e
  exact (mul_eq_zero.mp e).resolve_right (mul_ne_zero (c.weight i) hn)

theorem ratio_separation (i : I) (hi : i ∈ bad t s p q) (hq : q.eval (s i) ≠ 0)
    (j : I) : p.eval (s i) / q.eval (s i) ≠ t j := by
  intro he
  by_cases e : i = j
  · subst j
    exact hi ((div_eq_iff hq).mp he)
  obtain ⟨f,hf,h0,hn⟩ := c.separate i j e
  have hz := transfer_root t s w H p q c a f hf i h0
  have d := polynomial_lt (by decide) (c.bound hf)
  rw [ratio_eval _ _ _ (by omega) _ _ ((div_eq_iff hq).mp he)] at hz
  exact mul_ne_zero hn (pow_ne_zero _ hq) hz

end
end Rank39
