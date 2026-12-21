module

public import Growth334
public import Member334

@[expose] public section

/-! In the z = 4 case every multiplier annihilating a label in a
growing block drops rank on that block's two-dimensional test space. -/
namespace Rank334
open MMRank Matrix Module Rank344
noncomputable section
variable {K I : Type*} [Field K] [Fintype I]
variable (a : Alg K I) (η : P K)

def Live : Prop := ∀ i, ∃ y ∈ restB a η, y i ≠ 0

theorem b_dim (hη : η ≠ 0) : finrank K (restB a η) = 8 := by
  have hf := dimF η hη
  have hq : 1 ≤ Fintype.card (Fin 3) := by decide
  have hex : finrank K (coordinateHyperplane η) = Fintype.card (Fin 3) - 1 := hf
  obtain ⟨_,hb,_⟩ := a.restricted_dimensions _ 1 hq hex
  simp only [Fintype.card_fin] at hb
  exact hb

def scaledSecond (u : P K) : Z a η →ₗ[K] restB a η :=
  ((LinearMap.mulLeft K (word a η u)).domRestrict (Z a η)).codRestrict _ (by
    intro z
    exact mem_conductor.mp z.property _ ⟨_,(hyperplaneInput η u).property,rfl⟩)

theorem scaled_apply (z : Z a η) (u : P K) :
    (scaledSecond a η u z).val = a.betaOnLinearInto (coordinateHyperplane η)
      (a.secondConductorIntoFamily η z u) := by
  rw [a.betaOnLinearInto_secondConductor]
  rfl

theorem beta_inj : Function.Injective (a.betaOnLinearInto (coordinateHyperplane η)) := by
  intro A B h
  have e := rowLinearEquiv.symm.injective (a.beta_injective h)
  apply LinearMap.ext
  intro x
  exact Subtype.ext (DFunLike.congr_fun e x)

theorem repeated_value (w : Window a η) (live : Live a η)
    (hz : finrank K (Z a η) = 4) (u v : P K) (un : u ≠ 0)
    (i : I) (hu : word a η u i = 0) (hv : word a η v i = 0) :
    ∃ z : Z a η, z ≠ 0 ∧ blocked (a.secondConductorIntoFamily η) u ≤
      (a.secondConductorIntoFamily η z v).ker := by
  let F : (Z a η × Z a η) →ₗ[K] restB a η :=
    (scaledSecond a η v).comp (LinearMap.fst _ _ _) -
    (scaledSecond a η u).comp (LinearMap.snd _ _ _)
  have kn : F.ker ≠ ⊥ := by
    intro h
    have inj := LinearMap.ker_eq_bot.mp h
    have dim : finrank K (Z a η × Z a η) = finrank K (restB a η) := by
      rw [Module.finrank_prod,hz,b_dim a η w.nonzero]
    have sur := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank dim).mp inj
    obtain ⟨y,hy,yn⟩ := live i
    obtain ⟨⟨z,t⟩,e⟩ := sur ⟨y,hy⟩
    have zero := congrArg (fun p : restB a η => p.val i) e
    change word a η v i * z.val i - word a η u i * t.val i = y i at zero
    rw [hu,hv,zero_mul,zero_mul,sub_self] at zero
    exact yn zero.symm
  obtain ⟨⟨z,t⟩,hm,hn⟩ := F.ker.ne_bot_iff.mp kn
  have eq : scaledSecond a η v z = scaledSecond a η u t := sub_eq_zero.mp hm
  have he := congrArg Subtype.val eq
  rw [scaled_apply,scaled_apply] at he
  have e := beta_inj a η he
  refine ⟨z,?_,?_⟩
  · intro ez
    have nz := a.secondConductorIntoFamily_nz η w.nonzero w.one w.nz
    have et : t = 0 := (nz t u (by rw [← e,ez,map_zero];rfl)).resolve_right un
    exact hn (by rw [ez,et];rfl)
  intro y hy
  rw [LinearMap.mem_ker,e]
  exact mem_blocked.mp hy t

variable [IsAlgClosed K]

theorem drop (w : Window a η) (live : Live a η)
    (hz : finrank K (Z a η) = 4) (growth : finrank K (E a η) = finrank K (D a η) + 1)
    (u : P K) (G : Set I) (g : Growing a η u G) (i : I) (hi : i ∈ G)
    (v : P K) (hv : word a η v i = 0) :
    ∃ C ∈ sectionMaps a η G, C ≠ 0 ∧ C v = 0 := by
  let Y := sectionMaps a η G
  let B := a.secondConductorIntoFamily η
  let L := blocked B u
  have nz := a.secondConductorIntoFamily_nz η w.nonzero w.one w.nz
  have small : finrank K L ≤ 2 := blocked_cap (K := K) (A := ↥(Z a η))
    B nz (by omega) (dimF η w.nonzero) u g.nonzero
  have sym : Y ≤ jointSymmetrizer B := (section_sub a η G).trans (H_sym a η w.nonzero)
  have into (C : Y) : C.val.range ≤ L :=
    range_blocked (sym C.property) (g.eval _ C.property)
  let p : Y →ₗ[K] S K := (LinearMap.applyₗ v).comp Y.subtype
  by_contra! bad
  have inj : Function.Injective p := by
    intro C D he
    apply sub_eq_zero.mp
    apply Subtype.ext
    by_contra hn
    exact bad _ (C-D).property hn (by
      change C.val v - D.val v = 0
      exact sub_eq_zero.mpr he)
  have dim : finrank K p.range = 2 := (LinearMap.finrank_range_of_inj inj).trans g.dim
  have sub : p.range ≤ L := by
    rintro _ ⟨C,rfl⟩
    exact into C ⟨v,rfl⟩
  have eq := Submodule.eq_of_le_of_finrank_le sub (small.trans_eq dim.symm)
  obtain ⟨z,zn,kill⟩ := repeated_value a η w live hz u v g.nonzero i (g.letters i hi) hv
  apply zn
  apply no_missing a η w growth u g.nonzero L (by rwa [← eq]) le_rfl z
  intro t y hy
  change y ∈ L at hy
  rw [← eq] at hy
  obtain ⟨C,rfl⟩ := hy
  change B z t (C.val v) = 0
  rw [sym C.property z t v]
  exact kill (into C ⟨t,rfl⟩)

end
end Rank334

#print axioms Rank334.drop
