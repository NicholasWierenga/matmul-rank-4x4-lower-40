module

public import FiveRequired

@[expose] public section

/-! Any two independent rows of a good hyperplane are on a
second good hyperplane. Bound the plane conductor from below
by counting their two hyperplane conductors. -/
namespace Five39
open Matrix Module MMRank Projection44 Rank38 Square39 Moving39 Rank344
noncomputable section
variable {K I : Type*} [Field K] [Fintype I]
variable {a : Square K I} {η : V K} {J : Chart K} {u : P3 K}

abbrev pairZ (a : Square K I) (η r s : V K) :=
  conductor (B0 a η) (plane (words a η r) (words a η s))

variable {S : Set (V K)} {n : ℕ} {f : V K} (G : Window a η S n)
include G

theorem second_center [Infinite K] (hf : f ∈ S) (r s : V K) (rn : r ≠ 0) (sn : s ≠ 0)
    (hr : f ⬝ᵥ r = 0) (hs : f ⬝ᵥ s = 0) :
    ∃ g ∈ S, g ∉ Submodule.span K {f} ∧ g ⬝ᵥ r = 0 ∧ g ⬝ᵥ s = 0 := by
  let P := coordinateHyperplane r ⊓ coordinateHyperplane s
  let L := Submodule.span K {f}
  have bad : ¬P ≤ L := by
    intro h
    have e := Submodule.finrank_sup_add_finrank_inf_eq (coordinateHyperplane r) (coordinateHyperplane s)
    have cap := (coordinateHyperplane r ⊔ coordinateHyperplane s).finrank_le
    rw [show finrank K (V K) = 4 by simp [V]] at cap
    have lim := Submodule.finrank_mono h
    unfold P L at lim
    rw [finrank_span_singleton (G.center _ hf).1] at lim
    have h1 := hyper_dim _ rn
    have h2 := hyper_dim _ sn
    omega
  have hp : f ∈ P := ⟨(dotProduct_comm _ _).trans hr,(dotProduct_comm _ _).trans hs⟩
  have hl : f ∈ L := Submodule.subset_span (Set.mem_singleton _)
  obtain ⟨y,hy,out⟩ := Set.not_subset.mp bad
  obtain ⟨t,tn,good⟩ := G.line.line f hf y
  have hm := P.add_mem hp (P.smul_mem t hy)
  exact ⟨_,good,fun h => out ((Submodule.smul_mem_iff _ tn).mp ((L.add_mem_iff_right hl).mp h)),
    (dotProduct_comm _ _).trans hm.1,(dotProduct_comm _ _).trans hm.2⟩

theorem pair_lower [Infinite K] (hf : f ∈ S) (r s : V K) (rn : r ≠ 0) (sn : s ≠ 0)
    (hr : f ⬝ᵥ r = 0) (hs : f ⬝ᵥ s = 0) :
    n+n ≤ finrank K (pairZ a η r s) + finrank K (fullZ a η) := by
  obtain ⟨g,hg,out,hr',hs'⟩ := second_center G hf r s rn sn hr hs
  let Q : (I → K) →ₗ[K] V K →ₗ[K] QuotB a η :=
    { toFun := fun z => (B0 a η).mkQ.comp ((LinearMap.mulRight K z).comp (words a η))
      map_add' := by
        intro x y
        apply LinearMap.ext
        intro u
        change (B0 a η).mkQ (words a η u * (x+y)) =
          (B0 a η).mkQ (words a η u * x) + (B0 a η).mkQ (words a η u * y)
        rw [mul_add,map_add]
      map_smul' := by
        intro c x
        apply LinearMap.ext
        intro u
        change (B0 a η).mkQ (words a η u * (c • x)) =
          c • (B0 a η).mkQ (words a η u * x)
        rw [mul_smul_comm,map_smul] }
  have eq (f : V K) : fibre Q f = atZ a η f := by
    ext z
    rw [atZ_iff]
    exact ⟨fun h u hu => (Submodule.Quotient.mk_eq_zero _).mp (h u hu),
      fun h u hu => (Submodule.Quotient.mk_eq_zero _).mpr (h u hu)⟩
  have ker : Q.ker = fullZ a η := by
    ext z
    rw [fullZ_iff _ _ G.prep.hη,LinearMap.mem_ker]
    exact ⟨fun h u => (Submodule.Quotient.mk_eq_zero _).mp (DFunLike.congr_fun h u),
      fun h => LinearMap.ext (fun u => (Submodule.Quotient.mk_eq_zero _).mpr (h u))⟩
  have lo := pair_size Q S n (fun f h => by rw [eq,G.dim _ h]) _ hf _ hg out
  rw [ker] at lo
  have inc : fibre Q f ⊔ fibre Q g ≤ pairZ a η r s := by
    intro z hz
    rw [pairZ,plane_mem]
    exact ⟨(Submodule.Quotient.mk_eq_zero _).mp (pair_in Q f g r hr hr' hz),
      (Submodule.Quotient.mk_eq_zero _).mp (pair_in Q f g s hs hs' hz)⟩
  exact lo.ge.trans (Nat.add_le_add_right (Submodule.finrank_mono inc) _)

end
end Five39
