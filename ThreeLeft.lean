module

public import TwoUnits
public import LiftRank
public import ComponentBound

@[expose] public section

/-! Common defects lift across the full four-dimensional row space.
The resulting conductor is too large for the component bound. -/
namespace High39
open Matrix Module MMRank Projection44 Rank38 Square39 Moving39 Rank344 Five39
noncomputable section
variable {K I : Type*} [Field K] [Fintype I]
variable {a : Square K I} {η : V K} {J : Chart K} {u : P3 K}
variable {S : Set (V K)} {f g r s : V K}

variable {n : ℕ}

theorem full_lift [Infinite K] (G : Window a η S n) (hr : Fintype.card I = 38)
    (cond : Case n (finrank K (fullZ a η))) :
    ∃ W : Submodule K (QuotB a η), finrank K W + finrank K (fullZ a η) = n ∧
      ∀ v : V K, ∀ y ∈ W, tensor v y ∈ (globalDefect a η).range := by
  obtain ⟨f,hf⟩ := G.live
  have fn := (G.center f hf).1
  obtain ⟨v,hv⟩ := exists_dotProduct_eq_one _ fn
  let T := S ∩ {x | x ∉ coordinateHyperplane v}
  have ht : f ∈ T := ⟨hf,fun e => zero_ne_one ((show v ⬝ᵥ f = 0 from e).symm.trans hv)⟩
  have vg (x : V K) (h : x ∈ T) : x ⬝ᵥ v ≠ 0 :=
    fun e => h.2 ((dotProduct_comm v x).trans e)
  have H : Window a η T n := ⟨G.prep,G.line.inter (outside_open _),⟨f,ht⟩,
    fun g hg => G.center _ hg.1,fun g hg => G.dim _ hg.1⟩
  obtain ⟨r,s,rn,sn,out,lr,ls,rf,sf⟩ := two_units H hr ht
  refine ⟨values (globalDefect a η) v f,?_,?_⟩
  · have eq := fibre_size (globalDefect a η) f v (vg _ ht)
    rw [global_fibre,G.dim f hf,global_ker G.prep.hη] at eq
    unfold values
    rw [global_fibre]
    exact eq
  intro x y hy
  obtain ⟨u,w,ru,sw,e⟩ := split_rows out x
  rw [← e,map_add,LinearMap.add_apply]
  exact Submodule.add_mem _
    (all_in_slice H hr cond lr rn ht rf v vg y hy u ru)
    (all_in_slice H hr cond ls sn ht sf v vg y hy w sw)

theorem extension_iff (prep : Prepared a η) (W : Submodule K (QuotB a η)) (x : I → K) :
    x ∈ conductor (extensionBy a η W) (Rank344.M a η) ↔ ∀ v, globalDefect a η x v ∈ W := by
  rw [mem_conductor]
  constructor
  · exact fun h v => h _ (words_mem a η v)
  rintro h _ ⟨A,hA,rfl⟩
  obtain ⟨v,hv⟩ := hyperplaneInput_surjective η prep.hη ⟨A,hA⟩
  rw [← show (hyperplaneInput η v).val = A from congrArg Subtype.val hv]
  exact h v

theorem exclude_fixed [Infinite K] (G : Window a η S n) (hr : Fintype.card I = 38)
    (cond : Case n (finrank K (fullZ a η))) : False := by
  obtain ⟨W,dw,lifts⟩ := full_lift G hr cond
  let M := Rank344.M a η
  let N := extensionBy a η W
  let D := conductor N M
  have big := lifted_rank (globalDefect a η) W lifts D (extension_iff G.prep W)
  rw [global_ker G.prep.hη] at big
  have low := extend_upper G.prep.hη W
  change finrank K N ≤ _ at low
  have dm : finrank K M = 4 := by
    unfold M
    rw [Rank344.M,a.finrank_alphaOn,show finrank K (coordinateHyperplane η) = 3 from
      Nat.add_right_cancel (hyper_dim _ G.prep.hη),Fintype.card_fin]
  have sub : B0 a η ≤ N := by
    intro y hy
    change (B0 a η).mkQ y ∈ W
    rw [show (B0 a η).mkQ y = 0 from (Submodule.Quotient.mk_eq_zero _).mpr hy]
    exact W.zero_mem
  obtain ⟨_,_,_,_,_⟩ := cond
  have near : finrank K N ≤ finrank K (B0 a η) + 2 := by rw [b_dim _ _ G.prep.hη];omega
  have tiny := short_of_near M N _ sub near G.prep.hnz
  have growth : finrank K N ≤ finrank K D + 2 := by omega
  have bad : finrank K D ≤ 6 := small_conductor M N dm G.prep.h1 tiny growth
  omega

theorem three_left [IsAlgClosed K] (a : Square K I) (hn : a.toCoefficients.NonzeroTerms)
    (hr : Fintype.card I = 38) :
    ∃ b : Square K I, ∃ θ T m, Maximal b θ ∧ Thin b θ ∧ Window b θ T m ∧
      ((m = 6 ∧ finrank K (fullZ b θ) = 5) ∨
       (m = 7 ∧ finrank K (fullZ b θ) ∈ ({6,7} : Set ℕ))) := by
  obtain ⟨b,θ,T,m,mx,thin,G,cases⟩ := Growth.after_three a hn hr
  refine ⟨b,θ,T,m,mx,thin,G,?_⟩
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at cases ⊢
  by_contra bad
  exact exclude_fixed G hr (by constructor <;> omega)

end
end High39
#print axioms High39.small_conductor
#print axioms High39.full_lift
#print axioms High39.exclude_fixed
#print axioms High39.three_left
