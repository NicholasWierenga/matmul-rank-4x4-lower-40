module

public import LocalLift
public import SplitReading

@[expose] public section

/-! The three remaining incident lifts give an injective row
factor at every selected center. -/
namespace Moving39
open Matrix Module MMRank Projection44 Rank38 Square39
noncomputable section
variable {K I : Type*} [Field K] [Fintype I]
variable (a : Square K I) (η : V K)

variable {a η} {S : Set (V K)} {F : Factor a η}
namespace Incidence
variable (B : Incidence a η S F)


theorem read_kernel (hn : η ≠ 0) (f : V K) (hf : f ∈ B.T) (R : Reading a η F f B.r)
    (z : atZ a η f) (zero : R.L z = 0) : z.val ∈ fullZ a η := by
  apply clean_extension a η F.D hn f (B.clean hf) z.val (R.E z)
  intro u hu
  have eq : block a η z.val u = vecMulVec (F.D u) (R.E z).val := by
    apply rowLinearEquiv.injective
    rw [rowLinearEquiv_apply,rowLinearEquiv_apply]
    apply LinearMap.ext
    intro s
    obtain ⟨c,hc⟩ := R.eq u hu s
    rw [vecMulLinear_apply,vecMulLinear_apply,hc,zero,Submodule.coe_zero,
      smul_zero,add_zero,vecMul_vecMulVec]
  rw [← eq,block_beta _ _ z.property hu]

abbrev liftRow (f : V K) (hf : f ∈ B.T) (R : Reading a η F f B.r) :=
  (coordinateHyperplane η).subtype.comp (R.L.comp (B.inWord f (B.inP hf)))

theorem liftRow_inj (hn : η ≠ 0) (f : V K) (hf : f ∈ B.T) (fn : f ≠ 0)
    (R : Reading a η F f B.r) : Function.Injective (B.liftRow f hf R) := by
  apply LinearMap.ker_eq_bot.mp
  apply LinearMap.ker_eq_bot'.mpr
  intro k hk
  have hz : R.L (B.inWord f (B.inP hf) k) = 0 := Subtype.ext hk
  exact B.lift_zero _ (B.inP hf) fn k (B.read_kernel hn _ hf R _ hz)

theorem read_line (f : V K) (hf : f ∈ B.T) (R : Reading a η F f B.r)
    (u : V K) (hu : f ⬝ᵥ u = 0) (s : V K) (hs : s ⬝ᵥ F.D u = 0) :
    B.panel f u s ∈ Submodule.span K {B.liftRow f hf R} := by
  obtain ⟨c,hc⟩ := R.eq u hu s
  refine Submodule.mem_span_singleton.mpr ⟨c,?_⟩
  apply LinearMap.ext
  intro k
  have h := hc (B.inWord f (B.inP hf) k)
  rw [hs,zero_smul,zero_add] at h
  exact h.symm

theorem local_row [IsAlgClosed K] (G : Window a η S 4) (hr : Fintype.card I = 38)
    (f : V K) (hf : f ∈ B.T) :
    ∃ L : B.W →ₗ[K] V K, Function.Injective L ∧
      (∃ s : V K, s ⬝ᵥ F.D B.r = 0 ∧ B.panel f B.r s = L) ∧
      ∀ u : V K, f ⬝ᵥ u = 0 → ∀ s : V K, s ⬝ᵥ F.D u = 0 →
        B.panel f u s ∈ Submodule.span K {L} := by
  obtain ⟨c,J,R,rd,narrow,_⟩ := G.narrow hr rfl f (B.sub hf)
  have fn := (G.center f (B.sub hf)).1
  obtain ⟨A⟩ := split_reading _ _ F f B.r fn B.rn (B.at_r _ (B.inP hf)) (G.positive hr)
    c J R rd narrow
  refine ⟨B.liftRow f hf A,B.liftRow_inj G.prep.hη _ hf fn A,?_,B.read_line _ hf A⟩
  obtain ⟨s,hs,eq⟩ := A.source
  exact ⟨s,hs,LinearMap.ext (fun k => eq (B.inWord _ (B.inP hf) k))⟩

end Incidence
end
end Moving39
