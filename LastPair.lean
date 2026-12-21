module

public import TwoRanks
public import SevenTests

@[expose] public section

/-! At a center containing a live bijective row and a rank-two
row a simultaneous lift must already be full. This contradicts
the seven-dimensional lower bound by specialization. -/
namespace High39.Transfer
open Matrix Module MMRank Projection44 Rank38 Square39 Moving39 Rank344 Five39 High39.Planes
noncomputable section
variable {K I : Type*} [Field K] [Fintype I]
variable {a : Square K I} {η : V K} {J : Chart K} {u : P3 K}
variable {S : Set (V K)} {f g r s : V K}
variable {R : Test K} {b : V K}

variable {t p : V K}

theorem in_B (v : V K) (T : Table a η) :
    a.toCoefficients.beta (fromTable a η v T) ∈ B0 a η := by
  refine ⟨_,(mem_matricesInto _ _).mpr ?_,rfl⟩
  rintro _ ⟨x,rfl⟩
  rw [vecMulLinear_apply,table_row]
  exact (T _).property

theorem fst_full (prep : Prepared a η) (six : finrank K (fullZ a η) = 6)
    (hr : r ∈ lowRows a η) (live : Live a η p)
    (rf : f ⬝ᵥ r = 0) (pf : f ⬝ᵥ p = 0) (tn : t ⬝ᵥ f ≠ 0)
    (d : Data a η) (hd : d ∈ (lifted a η t f).ker) :
    d.1 ∈ fullZ a η := by
  have eq := (passes_iff tn d).mp hd
  obtain ⟨z,hz⟩ := low_table prep six hr d.2
  have e := hz.trans (eq r rf)
  have mem : words a η p * (d.1 - z.val) ∈ B0 a η := by
    rw [mul_sub,← eq p pf]
    exact Submodule.sub_mem _ (in_B _ _) (mem_conductor.mp z.property _ (words_mem _ _ _))
  have zero : words a η r * (words a η p * (d.1-z.val)) = 0 := by
    rw [mul_left_comm,mul_sub,e,sub_self,mul_zero]
  have rn : words a η r ≠ 0 := fun h => hr.1
    (words_injective _ _ prep.hη (h.trans (map_zero _).symm))
  have kill := (prep.hnz _ (words_mem _ _ _) _ mem zero).resolve_left rn
  have h : d.1 = z.val := by
    funext i
    have q : words a η p i * (d.1 i - z.val i) = 0 := congrFun kill i
    exact sub_eq_zero.mp ((mul_eq_zero.mp q).resolve_left (live i))
  rw [h]
  exact z.property

theorem at_special (prep : Prepared a η) (six : finrank K (fullZ a η) = 6)
    (hr : r ∈ lowRows a η) (live : Live a η p)
    (onto : Function.Surjective (normalizedRead a η p))
    (rf : f ⬝ᵥ r = 0) (pf : f ⬝ᵥ p = 0) (tn : t ⬝ᵥ f ≠ 0) :
    finrank K (lifted a η t f).ker ≤ 6 := by
  let L := (lifted a η t f).ker
  let P := (LinearMap.fst K (I → K) (Table a η)).domRestrict L
  have img : P.range ≤ fullZ a η := by
    rintro _ ⟨d,rfl⟩
    exact fst_full prep six hr live rf pf tn d.val d.property
  have inj : Function.Injective P := by
    intro x y eq
    have ex := (passes_iff tn x.val).mp x.property p pf
    have ey := (passes_iff tn y.val).mp y.property p pf
    have fst : x.val.1 = y.val.1 := eq
    rw [fst,← ey] at ex
    have mat := a.beta_injective ex
    apply Subtype.ext
    apply Prod.ext fst
    apply LinearMap.ext
    intro u
    obtain ⟨w,rfl⟩ := onto u
    apply Subtype.ext
    rw [← table_row,← table_row,mat]
  have le := Submodule.finrank_mono img
  rwa [LinearMap.finrank_range_of_inj inj,six] at le

omit [Fintype I] in
theorem center_pair (r p : V K) : ∃ f : V K, f ≠ 0 ∧ f ⬝ᵥ r = 0 ∧ f ⬝ᵥ p = 0 := by
  let T := (dotProductBilin K K r).prod (dotProductBilin K K p)
  have ne : T.ker ≠ ⊥ := LinearMap.ker_ne_bot_of_finrank_lt (by simp [Module.finrank_prod])
  obtain ⟨f,hf,fn⟩ := T.ker.ne_bot_iff.mp ne
  exact ⟨f,fn,(dotProduct_comm _ _).trans (congrArg Prod.fst (LinearMap.mem_ker.mp hf)),
    (dotProduct_comm _ _).trans (congrArg Prod.snd (LinearMap.mem_ker.mp hf))⟩

theorem no_seven_six [IsAlgClosed K] (G : Window a η S 7) (hr : Fintype.card I = 38)
    (six : finrank K (fullZ a η) = 6) : False := by
  obtain ⟨r,low⟩ := some_low G hr six.ge
  obtain ⟨p,live,onto⟩ := live_onto G hr six.ge
  obtain ⟨f,fn,rf,pf⟩ := center_pair r p
  obtain ⟨t,ht⟩ := exists_dotProduct_eq_one _ fn
  have tn : t ⬝ᵥ f ≠ 0 := by rw [ht];exact one_ne_zero
  have hi := at_special G.prep six low live onto rf pf tn
  have lo := seven_tests G hr six.ge tn
  exact (by decide : ¬(7:ℕ) ≤ 6) (lo.trans hi)

theorem last_pair [IsAlgClosed K] (a : Square K I) (hn : a.toCoefficients.NonzeroTerms)
    (hr : Fintype.card I = 38) :
    ∃ b : Square K I, ∃ θ T, Maximal b θ ∧ Thin b θ ∧ Window b θ T 6 ∧
      finrank K (fullZ b θ) = 5 := by
  obtain ⟨b,θ,T,m,mx,thin,G,cases,eq⟩ := two_left a hn hr
  rcases cases with h|h
  · exact ⟨b,θ,T,mx,thin,h ▸ G,by omega⟩
  exact (no_seven_six (h ▸ G) hr (by omega)).elim

end
end High39.Transfer
#print axioms High39.Transfer.transfer
#print axioms High39.Transfer.seven_tests
#print axioms High39.Transfer.last_pair
