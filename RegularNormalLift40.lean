module

public import RegularLift40
public import SecondAll40

@[expose] public section

/-! Normalize a defect lift by its value at the common row. -/
namespace Length39.Three
open Matrix Module MMRank Projection44 Rank38 Square39 Moving39 Rank344 Five39 High39
open High39.Last
noncomputable section
variable {K I : Type*} [Field K] [Fintype I]
variable {c : I → Kˣ} {S : Set (V K)} {r s x y g t : V K}
variable {a : Square K I} {η f : V K} {J : Chart K} {R : Test K} {u v : P3 K}


def Coordinates (T : FullAction a η r) (q : I → K) (b : V K) : Prop :=
  ∀ f : V K, ∃ y : I → K, ∃ c : V K, ∀ x : V K, ∃ C : M4 K,
    words a η x * y = a.toCoefficients.gamma C + (f ⬝ᵥ x) • q ∧
    ∀ t : V K, t ᵥ* C = T.P x (T.P t c + (f ⬝ᵥ t) • b)

namespace FirstLift
variable {δ : firstRoom a η} (D : FirstLift a η δ)

def extra (h x : V K) := h ᵥ* Second.betaOut a (words a η x * D.q)

theorem swap (h : V K) (one : h ⬝ᵥ η = 1) (f x y : V K) :
    y ᵥ* D.C f x + (f ⬝ᵥ x) • D.extra h y =
    x ᵥ* D.C f y + (f ⬝ᵥ y) • D.extra h x := by
  have eq (u v : V K) : h ᵥ* Second.betaOut a (words a η v * (words a η u * D.y f)) =
      v ᵥ* D.C f u + (f ⬝ᵥ u) • D.extra h v := by
    rw [D.eq,mul_add,mul_smul_comm,map_add,map_smul,vecMul_add,vecMul_smul]
    change h ᵥ* Second.betaOut a (a.toCoefficients.alpha (vecMulVec η v) * _) + _ = _
    rw [Second.beta_gamma,vecMulVec_mul,vecMul_vecMulVec,one,one_smul]
    rfl
  rw [← eq x y,← eq y x,mul_left_comm]

theorem extra_eq (T : FullAction a η r) (zero : ∀ z v, D.prod z v = 0)
    (h : V K) (one : h ⬝ᵥ η = 1) (x : V K) :
    D.extra h x = T.P x (D.extra h r) := by
  obtain ⟨f,fn,fr,fx⟩ := paired_column r x
  obtain ⟨y,hy⟩ := exists_dotProduct_eq_one _ fn
  have fy := (dotProduct_comm f y).trans hy
  have val (v) : v ᵥ* D.C f r =
      T.P v (r ᵥ* D.C f r) + (f ⬝ᵥ v) • D.extra h r := by
    have e := D.swap h one f r v
    rw [fr,zero_smul,add_zero,D.transport T (fun z => zero z r) _ (Or.inr zero) v] at e
    exact e
  have e := D.swap h one f x y
  rw [D.transport T (fun z => zero z r) _ (Or.inr zero) x,
    D.transport T (fun z => zero z r) _ (Or.inr zero) y,val y,val x,fx,fy,
    zero_smul,zero_smul,one_smul,one_smul,add_zero,add_zero,map_add,T.commute] at e
  exact (add_left_cancel e).symm

theorem normalize (T : FullAction a η r) (zero : ∀ z v, D.prod z v = 0)
    (h : V K) (one : h ⬝ᵥ η = 1) : Coordinates T D.q (D.extra h r) := by
  intro f
  let c := r ᵥ* D.C f r - (f ⬝ᵥ r) • D.extra h r
  refine ⟨D.y f,c,fun x => ⟨D.C f x,D.eq f x,?_⟩⟩
  intro t
  rw [D.transport T (fun z => zero z r) _ (Or.inr zero) x]
  apply congrArg (T.P x)
  have e := D.swap h one f r t
  rw [D.transport T (fun z => zero z r) _ (Or.inr zero) t,
    D.extra_eq T zero h one t] at e
  unfold c
  rw [map_sub,map_smul,sub_add_eq_add_sub]
  exact eq_sub_of_add_eq e

end FirstLift

theorem RegularCase.coordinates [IsAlgClosed K] (A : RegularCase a η S)
    (T : FullAction a η r) (δ : firstRoom a η) :
    ∃ q b, a.toCoefficients.gamma.range.mkQ q = δ.val ∧ Coordinates T q b := by
  obtain ⟨D⟩ := A.lift δ
  obtain ⟨E,he⟩ := D.adjust T
  obtain ⟨h,one⟩ := exists_dotProduct_eq_one _ A.data.win.prep.hη
  exact ⟨E.q,_,E.repr,E.normalize T (E.all_zero T he) h one⟩

theorem Coordinates.sub {T : FullAction a η r} {q p : I → K} {b d : V K}
    (G : Coordinates T q b) (H : Coordinates T p d) (k : K) :
    Coordinates T (q-k • p) (b-k • d) := by
  intro f
  obtain ⟨y,c,hc⟩ := G f
  obtain ⟨z,e,he⟩ := H f
  refine ⟨y-k • z,c-k • e,?_⟩
  intro x
  obtain ⟨C,eq,h⟩ := hc x
  obtain ⟨E,eq',h'⟩ := he x
  refine ⟨C-k • E,?_,?_⟩
  · rw [mul_sub,mul_smul_comm,eq,eq',map_sub,map_smul,smul_add,smul_sub,
      smul_comm k (f ⬝ᵥ x)]
    abel
  intro t
  rw [vecMul_sub,vecMul_smul,h,h',← map_smul,← map_sub]
  apply congrArg (T.P x)
  rw [map_sub,map_smul,smul_sub,smul_add,smul_comm k (f ⬝ᵥ t)]
  abel

theorem RegularCase.singular_coordinates [IsAlgClosed K] (A : RegularCase a η S)
    (T : FullAction a η r) :
    ∃ q b, q ∉ a.toCoefficients.gamma.range ∧ Coordinates T q b ∧ ¬ Function.Injective (T.P.flip b) := by
  have dim := A.room
  obtain ⟨u,hu,un⟩ := (firstRoom a η).ne_bot_iff.mp (Submodule.one_le_finrank_iff.mp (by omega))
  have notle : ¬ firstRoom a η ≤ Submodule.span K {u} := by
    intro sub
    have cost := Submodule.finrank_mono sub
    rw [dim,finrank_span_singleton un] at cost
    contradiction
  obtain ⟨v,hv,out⟩ := Set.not_subset.mp notle
  obtain ⟨p,d,ep,cp⟩ := A.coordinates T ⟨u,hu⟩
  obtain ⟨q,b,eq,cq⟩ := A.coordinates T ⟨v,hv⟩
  change a.toCoefficients.gamma.range.mkQ p = u at ep
  change a.toCoefficients.gamma.range.mkQ q = v at eq
  by_cases inj : Function.Injective (T.P.flip d)
  · let L := LinearEquiv.ofBijective (T.P.flip d) ⟨inj,LinearMap.injective_iff_surjective.mp inj⟩
    let F : End K (V K) := L.symm.toLinearMap.comp (T.P.flip b)
    obtain ⟨k,hk⟩ := F.exists_eigenvalue
    obtain ⟨x,hx⟩ := hk.exists_hasEigenvector
    refine ⟨_,_,?_,cq.sub cp k,?_⟩
    · intro h
      have zero : a.toCoefficients.gamma.range.mkQ (q-k • p) = 0 :=
        (Submodule.Quotient.mk_eq_zero _).mpr h
      rw [map_sub,map_smul,ep,eq] at zero
      exact out (Submodule.mem_span_singleton.mpr ⟨k,(sub_eq_zero.mp zero).symm⟩)
    intro hi
    apply hx.2
    apply hi
    rw [map_zero]
    have e := congrArg L hx.apply_eq_smul
    change L (L.symm (T.P x b)) = _ at e
    rw [LinearEquiv.apply_symm_apply,map_smul] at e
    change T.P x (b-k • d) = 0
    rw [map_sub,map_smul]
    exact sub_eq_zero.mpr e
  exact ⟨p,d,fun h => un (ep.symm.trans ((Submodule.Quotient.mk_eq_zero _).mpr h)),cp,inj⟩

end
end Length39.Three

#print axioms Length39.Three.RegularCase.singular_coordinates

