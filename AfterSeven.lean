module

public import FourZero
public import EmptyFour
public import NoKernelLarge

@[expose] public section

/-! The full second conductor has dimension at most seven. -/
namespace High39
open Matrix Module MMRank Projection44 Rank38 Square39 Moving39 Rank344 Five39
noncomputable section
variable {K I : Type*} [Field K] [Fintype I]
variable {a : Square K I} {η : V K} {J : Chart K} {u : P3 K}
variable {S : Set (V K)} {f g r s : V K}

variable {R : Test K} {n : ℕ}

theorem as_prepared (rd : Ready a η J R f) : Prepared a η :=
  ⟨rd.core.hη,rd.core.hgen,rd.core.hreg,rd.nonzero,M_sub _ _ _ rd.core.h1,rd.core.hnz,rd.hdir⟩

theorem five_singular [IsAlgClosed K] (d : finrank K (planeValues a η) = 5) (J : Chart K) :
    ∃ u : P3 K, u ≠ 0 ∧ ∃ b : V K, b ≠ 0 ∧ response a η (u ᵥ* J) b = 0 := by
  let _ : AddCommGroup (planeValues a η) := Submodule.addCommGroup (R:=K) (M:=FullOutput a η) _
  let T := (normalizedRead a η).comp J.vecMulLinear
  obtain ⟨u,un,b,bn,kill⟩ := bigger_drop (K:=K) (A:=P3 K) (Y:=V K) (F:=planeValues a η)
    (by simp [P3]) (by simp [V]) d.le T
  exact ⟨u,un,b,bn,congrArg Subtype.val kill⟩

theorem span_four [IsAlgClosed K] (rd : Ready a η J R f) (hr : Fintype.card I = 38)
    (many : 7 ≤ finrank K (fullZ a η)) : finrank K (planeValues a η) = 4 := by
  have prep := as_prepared rd
  have high := at_most_five (a:=a) prep.hη hr
  have low := at_least_four prep many
  by_contra ne
  have d : finrank K (planeValues a η) = 5 := by omega
  obtain ⟨u,un,b,bn,kill⟩ := five_singular d J
  have vn : u ᵥ* J ≠ 0 := fun h => un (rows_inj _ _ rd.core.hR (h.trans J.vecMulLinear.map_zero.symm))
  obtain ⟨dim,codes⟩ := control rd hr d un bn kill (cap_ker prep many _ vn)
  have read := fun i hi => combined_reads prep many d i (codes i hi)
  have count := at_most_four_zero rd hr many d vn read
  let U := evaluatedDual a η (u ᵥ* J) b
  have pos : 1 ≤ finrank K (coordinateOrthogonal U) := by
    rw [finrank_coordinateOrthogonal,Fintype.card_fin,show finrank K U = 3 from dim]
  obtain ⟨p,hp,pn⟩ := (coordinateOrthogonal U).ne_bot_iff.mp (Submodule.one_le_finrank_iff.mp pos)
  have supp := supported_at p hp
  exact pn (empty_at_four rd.nonzero hr _ count p
    (simple_in_core a _ p b bn ((Coefficients.mem_supportedTests _ _ _).mp supp)))

theorem full_upper [IsAlgClosed K] (G : Window a η S n)
    (hr : Fintype.card I = 38) (thin : Thin a η) :
    finrank K (fullZ a η) ≤ 7 := by
  obtain ⟨f,hf⟩ := G.live
  obtain ⟨_,c,J,R,_,rd,_⟩ := G.center f hf
  rw [← full_dim_rescale a η G.prep.hη c]
  by_contra! bad
  exact bad.not_ge (upper_seven (as_prepared rd) thin (span_four rd hr (by omega)))

theorem after_seven [IsAlgClosed K] (a : Square K I) (hn : a.toCoefficients.NonzeroTerms)
    (hr : Fintype.card I = 38) :
    ∃ b : Square K I, ∃ θ T m, Maximal b θ ∧ Thin b θ ∧ Window b θ T m ∧
      6 ≤ m ∧ m ≤ 8 ∧ 3*m ≤ 12 + 2*finrank K (fullZ b θ) ∧
      3 ≤ finrank K (fullZ b θ) ∧ finrank K (fullZ b θ) ≤ 7 ∧
      (m = 6 → finrank K (fullZ b θ) ≤ 5) := by
  obtain ⟨b,θ,T,m,mx,thin,G,lo,_,h,d,eq⟩ := after_equal a hn hr
  have hi := full_upper G hr thin
  exact ⟨b,θ,T,m,mx,thin,G,lo,by omega,h,d,hi,eq⟩

end
end High39
#print axioms High39.span_four
#print axioms High39.no_kernel_large
#print axioms High39.upper_seven
#print axioms High39.after_seven
