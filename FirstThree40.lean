module

public import SecondAll40
public import SymmetricFull40
public import ProlongTen40

@[expose] public section

/-! When the full row evaluations are onto, a map symmetrizing every
member on a hyperplane can be recovered from its value at one row.
The moving-center argument only needs a bilinear map with no zero divisors. -/
namespace Length39.Extend
open Matrix Module MMRank Projection44 Rank38 Square39 Moving39 Rank344 Five39 High39
noncomputable section
variable {K Y : Type*} [Field K] [AddCommGroup Y] [Module K Y] [FiniteDimensional K Y]
variable {B : V K →ₗ[K] V K →ₗ[K] Y} {u v f g : V K} {S : Set (V K)}

def regular (B : V K →ₗ[K] V K →ₗ[K] Y) : Prop :=
  ∀ x : V K, x ≠ 0 → Function.Injective (B x)

def ob (B : V K →ₗ[K] V K →ₗ[K] Y) (u : V K) :
    V K →ₗ[K] V K →ₗ[K] (Y ⧸ (B u).range) :=
  ((B u).range.mkQ.compRight K).comp B.flip

omit [FiniteDimensional K Y] in
theorem ob_iff (B : V K →ₗ[K] V K →ₗ[K] Y) (u x z : V K) :
    ob B u x z = 0 ↔ B z x ∈ (B u).range :=
  Submodule.Quotient.mk_eq_zero _

theorem no_compression [IsAlgClosed K] (reg : regular B) (un : u ≠ 0)
    (T : Submodule K (V K)) (dim : finrank K T = 3)
    (L : Submodule K (Y ⧸ (B u).range)) (low : finrank K L ≤ 1)
    (inc : ∀ x ∈ T, (ob B u x).range ≤ L) : False := by
  let M := (B u).range
  let R := L.comap M.mkQ
  have eq := count_kernel M.mkQ R
  have sub : M ≤ R := by
    intro y hy
    change M.mkQ y ∈ L
    rw [show M.mkQ y = 0 from (Submodule.Quotient.mk_eq_zero _).mpr hy]
    exact L.zero_mem
  rw [Submodule.ker_mkQ,inf_eq_right.mpr sub] at eq
  have hi : finrank K R ≤ 5 := by
    have le := Submodule.finrank_mono (show R.map M.mkQ ≤ L from Submodule.map_comap_le _ _)
    have b : finrank K M ≤ 4 := (B u).finrank_range_le.trans_eq (by simp [V])
    exact eq.ge.trans (Nat.add_le_add (le.trans low) b)
  let A : T →ₗ[K] V K →ₗ[K] R :=
    { toFun := fun t => (B.flip t.val).codRestrict R
        (fun x => inc t.val t.property ⟨x,rfl⟩)
      map_add' := by
        intro s t
        apply LinearMap.ext
        intro x
        exact Subtype.ext (map_add (B x) s.val t.val)
      map_smul' := by
        intro c t
        apply LinearMap.ext
        intro x
        exact Subtype.ext (map_smul (B x) c t.val) }
  obtain ⟨t,tn,x,xn,e⟩ := bigger_drop dim (by simp [V]) hi A
  exact tn (Subtype.ext (reg x xn ((congrArg Subtype.val e).trans (map_zero _).symm)))

theorem compressed [IsAlgClosed K] (reg : regular B) (un : u ≠ 0)
    (L : Submodule K (Y ⧸ (B u).range)) (low : finrank K L ≤ 1)
    (T : Submodule K (V K)) (inc : ∀ x ∈ T, (ob B u x).range ≤ L) :
    finrank K T ≤ 2 := by
  by_contra! big
  by_cases h : finrank K T = 3
  · exact no_compression reg un T h L low inc
  have eq : T = ⊤ := Submodule.eq_top_of_finrank_eq (le_antisymm (Submodule.finrank_le _)
    (by rw [show finrank K (V K) = 4 by simp [V]];omega))
  exact no_compression reg un (coordinateHyperplane u) (Nat.add_right_cancel (hyper_dim _ un))
    L low (fun x _ => inc x (by rw [eq];trivial))

omit [FiniteDimensional K Y] in
theorem kernel_one [IsAlgClosed K] (reg : regular B) (un : u ≠ 0) :
    finrank K (ob B u).ker ≤ 1 := by
  let N := (ob B u).ker
  let M := (B u).range
  have size : finrank K (V K) = finrank K M := (LinearMap.finrank_range_of_inj (reg u un)).symm
  let A : V K →ₗ[K] N →ₗ[K] M :=
    { toFun := fun x => ((B x).domRestrict N).codRestrict M
        (fun t => (ob_iff B u _ x).mp (DFunLike.congr_fun (LinearMap.mem_ker.mp t.property) x))
      map_add' := by
        intro x y
        apply LinearMap.ext
        intro t
        exact Subtype.ext (DFunLike.congr_fun (map_add B x y) t.val)
      map_smul' := by
        intro c x
        apply LinearMap.ext
        intro t
        exact Subtype.ext (DFunLike.congr_fun (map_smul B c x) t.val) }
  exact finrank_right_le_one_of_nonsingular_bilinear size A (fun x t e => by
    by_cases xn : x = 0
    · exact Or.inl xn
    exact Or.inr (Subtype.ext (reg x xn ((congrArg Subtype.val e).trans (map_zero _).symm))))

end
end Length39.Extend
#print axioms Length39.Extend.compressed
#print axioms Length39.Extend.kernel_one

/-! A plane of directions cannot meet too many independent pure fibers. -/
namespace Length39.Extend
open Matrix Module MMRank Projection44 Rank38 Square39 Moving39 Rank344 Five39 High39
noncomputable section
variable {K Y : Type*} [Field K] [AddCommGroup Y] [Module K Y]
variable {Q : V K →ₗ[K] V K →ₗ[K] Y} {u v f g x y : V K} {S : Set (V K)}

theorem hit (hx : x ∈ fibre Q f) (nx : Q x ≠ 0) (fn : f ⬝ᵥ v ≠ 0) : Q x v ≠ 0 :=
  fun z => nx (LinearMap.mem_ker.mp (fibre_core _ _ _ hx v fn z))

theorem outside (hx : x ∈ fibre Q f) (hy : y ∈ fibre Q g) (yn : Q y ≠ 0)
    (out : g ∉ Submodule.span K {f}) : y ∉ Submodule.span K {x} := by
  obtain ⟨v,gn,zero⟩ := separate_row _ _ out
  rintro mem
  obtain ⟨c,e⟩ := Submodule.mem_span_singleton.mp mem
  apply hit hy yn gn
  rw [← e,map_smul,LinearMap.smul_apply,hx v (zero _ (Submodule.subset_span
    (Set.mem_singleton f))),smul_zero]

theorem fill (T : Submodule K (V K)) (cap : finrank K T ≤ 2) (tx : x ∈ T) (ty : y ∈ T)
    (hx : x ∈ fibre Q f) (hy : y ∈ fibre Q g) (xn : Q x ≠ 0) (yn : Q y ≠ 0)
    (out : g ∉ Submodule.span K {f}) :
    T = Submodule.span K {x} ⊔ Submodule.span K {y} := by
  have neq : x ≠ 0 := fun e => xn (by rw [e,map_zero])
  apply Eq.symm
  apply Submodule.eq_of_le_of_finrank_le
    (sup_le ((Submodule.span_singleton_le_iff_mem _ _).mpr tx)
      ((Submodule.span_singleton_le_iff_mem _ _).mpr ty))
  rw [Submodule.finrank_sup_span_singleton (outside hx hy yn out),finrank_span_singleton neq]
  exact cap

theorem abundant (wide : coversThree S)
    (T : Submodule K (V K)) (all : ∀ f ∈ S, ∃ x ∈ T, x ∈ fibre Q f ∧ Q x ≠ 0) :
    3 ≤ finrank K T := by
  by_contra! cap
  obtain ⟨f,hf,g,hg,out,k,hk,away⟩ := triple S wide
  obtain ⟨x,tx,hx,xn⟩ := all f hf
  obtain ⟨y,ty,hy,yn⟩ := all g hg
  obtain ⟨z,tz,hz,zn⟩ := all k hk
  obtain ⟨v,n,zero⟩ := separate_row _ _ away
  rw [fill T (by omega) tx ty hx hy xn yn out] at tz
  obtain ⟨_,ha,_,hb,rfl⟩ := Submodule.mem_sup.mp tz
  obtain ⟨a,rfl⟩ := Submodule.mem_span_singleton.mp ha
  obtain ⟨b,rfl⟩ := Submodule.mem_span_singleton.mp hb
  apply hit hz zn n
  rw [map_add,map_smul,map_smul,LinearMap.add_apply,LinearMap.smul_apply,LinearMap.smul_apply,
    hx v (zero _ (Submodule.subset_span (by simp))),
    hy v (zero _ (Submodule.subset_span (by simp))),smul_zero,smul_zero,add_zero]

theorem line (hx : x ∈ fibre Q f) (fn : f ≠ 0) : finrank K (Q x).range ≤ 1 := by
  have sub : coordinateHyperplane f ≤ (Q x).ker := fun v hv => hx v hv
  have h := Submodule.finrank_mono sub
  have d := hyper_dim f fn
  have a := (Q x).finrank_range_add_finrank_ker
  rw [show finrank K (V K) = 4 by simp [V]] at a
  have b := (Nat.add_le_add_left h (finrank K (Q x).range)).trans_eq a
  omega

end
end Length39.Extend
#print axioms Length39.Extend.abundant

/-! If three distinct centers in a pencil contribute nonzero pure
defects to a common two-space, their images are the same line. -/
namespace Length39.Extend
open Matrix Module MMRank Projection44 Rank38 Square39 Moving39 Rank344 Five39 High39
noncomputable section
variable {K Y : Type*} [Field K] [AddCommGroup Y] [Module K Y]
variable {Q : V K →ₗ[K] V K →ₗ[K] Y} {u v f g x y : V K} {S : Set (V K)}


theorem pair_line (T : Submodule K (V K)) (cap : finrank K T ≤ 2)
    (tx : x ∈ T) (ty : y ∈ T) (hx : x ∈ fibre Q f) (hy : y ∈ fibre Q g)
    (xn : Q x ≠ 0) (yn : Q y ≠ 0) (fn : f ≠ 0) (out : g ∉ Submodule.span K {f})
    {c : K} (cn : c ≠ 0) {z : V K} (tz : z ∈ T)
    (hz : z ∈ fibre Q (f+c • g)) (zn : Q z ≠ 0) : (Q y).range ≤ (Q x).range := by
  let L := Submodule.span K {f}
  have hf : f ∈ L := Submodule.subset_span (Set.mem_singleton f)
  have far : f+c • g ∉ L := fun h => out ((Submodule.smul_mem_iff L cn).mp
    ((L.add_mem_iff_right hf).mp h))
  have other : g ∉ Submodule.span K {f+c • g} := by
    intro mem
    let P := Submodule.span K {f+c • g}
    have inside : f ∈ P := by
      have e := P.sub_mem (Submodule.subset_span (Set.mem_singleton (f+c • g))) (P.smul_mem c mem)
      rwa [add_sub_cancel_right] at e
    have nn : f+c • g ≠ 0 := fun e => far (e.symm ▸ L.zero_mem)
    have eq := Submodule.eq_of_le_of_finrank_le
      ((Submodule.span_singleton_le_iff_mem _ _).mpr inside)
      (by unfold P;rw [finrank_span_singleton fn,finrank_span_singleton nn])
    exact out (eq.ge mem)
  obtain ⟨v,gv,zero⟩ := separate_row _ _ other
  have kill := hz v (zero _ (Submodule.subset_span (Set.mem_singleton _)))
  rw [fill T cap tx ty hx hy xn yn out] at tz
  obtain ⟨_,ha,_,hb,eq⟩ := Submodule.mem_sup.mp tz
  obtain ⟨a,rfl⟩ := Submodule.mem_span_singleton.mp ha
  obtain ⟨b,rfl⟩ := Submodule.mem_span_singleton.mp hb
  have bn : b ≠ 0 := by
    intro e
    apply outside hx hz zn far
    exact Submodule.mem_span_singleton.mpr ⟨a,by simpa [e] using eq⟩
  rw [← eq,map_add,map_smul,map_smul,LinearMap.add_apply,LinearMap.smul_apply,LinearMap.smul_apply] at kill
  have h : Q y v ∈ (Q x).range := by
    apply (Submodule.smul_mem_iff _ bn).mp
    rw [eq_neg_of_add_eq_zero_right kill]
    exact (Q x).range.neg_mem ((Q x).range.smul_mem a ⟨v,rfl⟩)
  rintro _ ⟨w,rfl⟩
  rw [fibre_value _ _ _ hy v gv w]
  exact (Q x).range.smul_mem _ h

end
end Length39.Extend
#print axioms Length39.Extend.pair_line

/-! On any open slice of a three-space, nonzero pure defects force
at least three input dimensions mapping into a single line. -/
namespace Length39.Extend
open Matrix Module MMRank Projection44 Rank38 Square39 Moving39 Rank344 Five39 High39
noncomputable section
variable {K Y : Type*} [Field K] [AddCommGroup Y] [Module K Y]
variable {Q : V K →ₗ[K] V K →ₗ[K] Y} {u v f g x y : V K} {S : Set (V K)}


def Narrow (Q : V K →ₗ[K] V K →ₗ[K] Y) : Prop :=
  ∀ L : Submodule K Y, finrank K L ≤ 1 → ∀ T : Submodule K (V K),
    (∀ x ∈ T, (Q x).range ≤ L) → finrank K T ≤ 2

def activeF (Q : V K →ₗ[K] V K →ₗ[K] Y) (f : V K) : Prop :=
  ∃ x, x ∈ fibre Q f ∧ Q x ≠ 0

theorem limited (narrow : Narrow Q) (W : Set (V K)) (wide : coversThree W)
    (L : Submodule K Y) (low : finrank K L ≤ 1)
    (hits : ∀ f ∈ W, ∃ x, x ∈ fibre Q f ∧ Q x ≠ 0 ∧ (Q x).range ≤ L) : False := by
  let P := ((L.mkQ.compRight K).comp Q).ker
  have char (x : V K) : x ∈ P ↔ (Q x).range ≤ L := by
    constructor
    · intro h
      rintro _ ⟨v,rfl⟩
      exact (Submodule.Quotient.mk_eq_zero _).mp (DFunLike.congr_fun (LinearMap.mem_ker.mp h) v)
    intro h
    exact LinearMap.mem_ker.mpr (LinearMap.ext fun v =>
      (Submodule.Quotient.mk_eq_zero _).mpr (h ⟨v,rfl⟩))
  have upper := narrow L low P fun x hx => (char x).mp hx
  apply (by decide : ¬(3:ℕ) ≤ 2)
  refine (abundant (Q:=Q) wide P ?_).trans upper
  intro f hf
  obtain ⟨x,hx,xn,h⟩ := hits f hf
  exact ⟨x,(char x).mpr h,hx,xn⟩

variable {U : Submodule K (V K)} [Infinite K]
theorem narrow_kernel (narrow : Narrow Q) (op : OpenLine K S) (dim : finrank K U = 3)
    (ne : (S ∩ (U : Set (V K))).Nonempty)
    (all : ∀ f ∈ S ∩ (U : Set (V K)), activeF Q f)
    (v : V K) (out : ¬ U ≤ coordinateHyperplane v) :
    finrank K (Q.flip v).ker ≤ 2 := by
  by_contra! large
  have d := (Q.flip v).finrank_range_add_finrank_ker
  rw [show finrank K (V K) = 4 by simp [V]] at d
  apply limited narrow _ (slices_avoid S op U dim ne _ out) (Q.flip v).range (by omega)
  intro f h
  obtain ⟨x,hx,xn⟩ := all f h.1
  have fv : f ⬝ᵥ v ≠ 0 := fun e => h.2 ((dotProduct_comm _ _).trans e)
  refine ⟨x,hx,xn,?_⟩
  rintro _ ⟨w,rfl⟩
  rw [fibre_value _ _ _ hx v fv w]
  exact (Q.flip v).range.smul_mem _ ⟨x,rfl⟩

theorem no_cover (narrow : Narrow Q) (op : OpenLine K S) (dim : finrank K U = 3)
    (ne : (S ∩ (U : Set (V K))).Nonempty)
    (all : ∀ f ∈ S ∩ (U : Set (V K)), activeF Q f) : False := by
  classical
  obtain ⟨f,hf,fn⟩ := covers_slice S op U dim ne ⊥ (by rw [finrank_bot];decide)
  have nz : f ≠ 0 := fn
  obtain ⟨x,hx,xn⟩ := all f hf
  have out : ¬ U ≤ Submodule.span K {f} := by
    intro h
    have e := Submodule.finrank_mono h
    rw [dim,finrank_span_singleton nz] at e
    contradiction
  apply limited narrow _ (slices_avoid S op U dim ne _ out) (Q x).range (line hx nz)
  rintro g ⟨hg,gn⟩
  obtain ⟨y,hy,yn⟩ := all g hg
  obtain ⟨c,cn,good⟩ := op.line f hf.1 g
  obtain ⟨z,hz,zn⟩ := all (f+c • g) ⟨good,U.add_mem hf.2 (U.smul_mem c hg.2)⟩
  let L := Submodule.span K ({f,g} : Set (V K))
  have small : finrank K L ≤ 2 := by
    have a := finrank_span_le_card (R:=K) ({f,g} : Set (V K))
    rw [Set.toFinset_card,Set.fintypeCard_eq_ncard] at a
    exact a.trans ((Set.ncard_insert_le _ _).trans (by rw [Set.ncard_singleton]))
  obtain ⟨h,hh,ho⟩ := covers_slice S op U dim ne L small
  obtain ⟨v,hv,kill⟩ := separate_row _ _ ho
  have cap := narrow_kernel narrow op dim ne all v
    (fun e => hv ((dotProduct_comm _ _).trans (e hh.2)))
  have a := kill f (Submodule.subset_span (by simp))
  have b := kill g (Submodule.subset_span (by simp))
  exact ⟨y,hy,yn,pair_line _ cap (hx v a) (hy v b) hx hy xn yn nz gn cn
    (hz v (by rw [add_dotProduct,smul_dotProduct,a,b,smul_zero,add_zero])) hz zn⟩

end
end Length39.Extend
#print axioms Length39.Extend.no_cover

/-! Extend compatible maps by forcing agreement on an open family
of hyperplanes through a fixed row. -/
namespace Length39.Extend
open Matrix Module MMRank Projection44 Rank38 Square39 Moving39 Rank344 Five39 High39
noncomputable section
variable {K Y : Type*} [Field K] [AddCommGroup Y] [Module K Y]
variable {Q : V K →ₗ[K] V K →ₗ[K] Y} {u v f g x y : V K} {S : Set (V K)}


variable {U : Submodule K (V K)}

theorem good_wide [Infinite K] (narrow : Narrow Q) (op : OpenLine K S) (dim : finrank K U = 3)
    (ne : (S ∩ (U : Set (V K))).Nonempty) :
    coversThree ((S ∩ (U : Set (V K))) ∩ {f | ¬ activeF Q f}) := by
  intro L small
  obtain ⟨f,hf,out⟩ := covers_slice _ op U dim ne L small
  let T := S ∩ {x | x ∉ L}
  have live : (T ∩ (U : Set (V K))).Nonempty := ⟨f,⟨hf.1,out⟩,hf.2⟩
  have some : ¬ ∀ g ∈ T ∩ (U : Set (V K)), activeF Q g :=
    no_cover narrow (op.inter (outside_open _)) dim live
  push Not at some
  obtain ⟨g,⟨⟨hg,go⟩,gu⟩,good⟩ := some
  exact ⟨g,⟨⟨hg,gu⟩,good⟩,go⟩

theorem three_axes (wide : coversThree S)
    (W : V K →ₗ[K] V K →ₗ[K] Y)
    (anti : ∀ x y, W x y = -W y x)
    (van : ∀ f ∈ S, ∀ x y : V K, f ⬝ᵥ x = 0 → f ⬝ᵥ y = 0 → W x y = 0) :
    W = 0 := by
  obtain ⟨f,hf,g,hg,out,h,hh,away⟩ := triple S wide
  obtain ⟨v,hv,off⟩ := separate_row _ _ away
  have fv := off f (Submodule.subset_span (by simp))
  have gv := off g (Submodule.subset_span (by simp))
  obtain ⟨t,gt,ft⟩ := separate_row _ _ out
  have tv : W v t = 0 := van f hf v t fv (ft _ (Submodule.subset_span (Set.mem_singleton _)))
  have live (x : V K) : W v x = 0 := by
    have e := van g hg v (x-((g ⬝ᵥ x)/(g ⬝ᵥ t)) • t) gv
      (by rw [dotProduct_sub,dotProduct_smul,smul_eq_mul,div_mul_cancel₀ _ gt,sub_self])
    rwa [map_sub,map_smul,tv,smul_zero,sub_zero] at e
  have all (x y : V K) (hy : h ⬝ᵥ y = 0) : W x y = 0 := by
    have e := van h hh (x-((h ⬝ᵥ x)/(h ⬝ᵥ v)) • v) y
      (by rw [dotProduct_sub,dotProduct_smul,smul_eq_mul,div_mul_cancel₀ _ hv,sub_self]) hy
    rwa [map_sub,map_smul,LinearMap.sub_apply,LinearMap.smul_apply,live,smul_zero,sub_zero] at e
  apply LinearMap.ext
  intro x
  apply LinearMap.ext
  intro y
  have e := all x (y-((h ⬝ᵥ y)/(h ⬝ᵥ v)) • v)
    (by rw [dotProduct_sub,dotProduct_smul,smul_eq_mul,div_mul_cancel₀ _ hv,sub_self])
  rwa [map_sub,map_smul,anti x v,live,neg_zero,smul_zero,sub_zero] at e

end
end Length39.Extend
#print axioms Length39.Extend.good_wide
#print axioms Length39.Extend.three_axes

/-! A regular bilinear map that admits a nonzero symmetrizing map on
each hyperplane of an open family admits a global invertible one. -/
namespace Length39.Extend
open Matrix Module MMRank Projection44 Rank38 Square39 Moving39 Rank344 Five39 High39
noncomputable section
variable {K Y : Type*} [Field K] [AddCommGroup Y] [Module K Y]
variable {Q : V K →ₗ[K] V K →ₗ[K] Y} {u v f g x y : V K} {S : Set (V K)}


variable {B : V K →ₗ[K] V K →ₗ[K] Y} {T : End K (V K)}

def Local (B : V K →ₗ[K] V K →ₗ[K] Y) (f : V K) (T : End K (V K)) : Prop :=
  (∃ v : V K, f ⬝ᵥ v = 0 ∧ T v ≠ 0) ∧
  ∀ x y : V K, f ⬝ᵥ x = 0 → f ⬝ᵥ y = 0 → B x (T y) = B y (T x)

theorem Local.kernel (h : Local B f T) (reg : regular B) (un : u ≠ 0)
    (fu : f ⬝ᵥ u = 0) (good : ¬activeF (ob B u) f) :
    T u ∈ (ob B u).ker ∧ T u ≠ 0 := by
  constructor
  · apply LinearMap.mem_ker.mpr
    by_contra bad
    apply good
    exact ⟨T u,fun x hx => (ob_iff _ _ _ _).mpr ⟨T x,h.2 u x fu hx⟩,bad⟩
  intro z
  obtain ⟨v,hv,nv⟩ := h.1
  exact nv (reg u un ((h.2 u v fu hv).trans (by rw [z,map_zero,map_zero])))

theorem extend [IsAlgClosed K] [FiniteDimensional K Y] (reg : regular B)
    (op : OpenLine K S) (ne : S.Nonempty) (nz : ∀ f ∈ S, f ≠ 0)
    (loc : ∀ f ∈ S, ∃ T, Local B f T) :
    ∃ D : End K (V K), Function.Injective D ∧ ∀ x y : V K, B x (D y) = B y (D x) := by
  obtain ⟨f,hf⟩ := ne
  have hdim : finrank K (coordinateHyperplane f) = 3 := Nat.add_right_cancel (hyper_dim _ (nz f hf))
  obtain ⟨u,hu,un⟩ := (coordinateHyperplane f).ne_bot_iff.mp
    (Submodule.one_le_finrank_iff.mp (by omega))
  let U := coordinateHyperplane u
  let A := ob B u
  let W := (S ∩ (U : Set (V K))) ∩ {f | ¬activeF A f}
  have width : coversThree W := good_wide (compressed reg un) op
    (Nat.add_right_cancel (hyper_dim _ un)) ⟨f,hf,(dotProduct_comm u f).trans hu⟩
  have exist (g) (hg : g ∈ W) : ∃ T, Local B g T ∧ T u ∈ A.ker ∧ T u ≠ 0 := by
    obtain ⟨T,hT⟩ := loc g hg.1.1
    exact ⟨T,hT,hT.kernel reg un ((dotProduct_comm _ _).trans hg.1.2) hg.2⟩
  obtain ⟨g,hg,_⟩ := width ⊥ (by rw [finrank_bot];decide)
  obtain ⟨T,_,kt,tn⟩ := exist g hg
  have eq := Submodule.eq_of_le_of_finrank_le
    ((Submodule.span_singleton_le_iff_mem _ _).mpr kt)
    ((kernel_one reg un).trans_eq (finrank_span_singleton tn).symm)
  let D := (B u).leftInverse.comp (B.flip (T u))
  have val (v : V K) : B u (D v) = B v (T u) := by
    have h := (ob_iff B u (T u) v).mp (DFunLike.congr_fun (LinearMap.mem_ker.mp kt) v)
    obtain ⟨y,hy⟩ := h
    change B u ((B u).leftInverse (B v (T u))) = _
    rw [← hy,LinearMap.leftInverse_apply_of_inj (LinearMap.ker_eq_bot.mpr (reg u un))]
  have inj : Function.Injective D := by
    apply (injective_iff_map_eq_zero _).mpr
    intro v hv
    by_contra vn
    exact tn (reg _ vn ((val v).symm.trans (by rw [hv,map_zero,map_zero])))
  let V₀ := (B.flip.comp D).flip
  let L := V₀ - V₀.flip
  have anti (x y : V K) : L x y = -L y x := (neg_sub _ _).symm
  have zero : L = 0 := by
    apply three_axes width _ anti
    intro h hh x y hx hy
    obtain ⟨R,rp,kr,rn⟩ := exist h hh
    obtain ⟨c,hc⟩ := Submodule.mem_span_singleton.mp (eq.ge kr)
    have cn : c ≠ 0 := fun e => rn (hc.symm.trans (by rw [e,zero_smul]))
    have scale (v) (hv : h ⬝ᵥ v = 0) : c • D v = R v := by
      apply reg u un
      rw [map_smul,val,← map_smul,hc,rp.2 u v ((dotProduct_comm _ _).trans hh.1.2) hv]
    change B x (D y) - B y (D x) = 0
    apply sub_eq_zero.mpr
    apply smul_right_injective (M:=Y) cn
    dsimp only
    rw [← map_smul (B x),← map_smul (B y),scale _ hx,scale _ hy,rp.2 x y hx hy]
  exact ⟨D,inj,fun x y => sub_eq_zero.mp (DFunLike.congr_fun (DFunLike.congr_fun zero x) y)⟩

end
end Length39.Extend
#print axioms Length39.Extend.extend

/-! Seven physical directions force surjective row evaluations.
Use the extension theorem on their common pairing. -/
namespace Length39
open Matrix Module MMRank Projection44 Rank38 Square39 Moving39 Rank344 Five39 High39
noncomputable section
variable {K I : Type*} [Field K] [Fintype I]
variable {a : Square K I} {η : V K} {J : Chart K} {u : P3 K}
variable {S : Set (V K)} {f g r s : V K}
variable {R : Test K} {n : ℕ}

open High39.Last High39.Planes

namespace Extend
variable (E : Submodule K (M4 K))

def pairing : V K →ₗ[K] V K →ₗ[K] Dual K E where
  toFun u :=
    { toFun := fun v => (dotProductBilin K K v).comp ((Full.rowEval u).domRestrict E)
      map_add' := by intros;rw [map_add,LinearMap.add_comp]
      map_smul' := by intros;rw [map_smul,LinearMap.smul_comp];rfl }
  map_add' := by
    intro u w
    apply LinearMap.ext
    intro v
    apply LinearMap.ext
    intro C
    change v ⬝ᵥ ((u+w) ᵥ* C.val) = v ⬝ᵥ (u ᵥ* C.val) + v ⬝ᵥ (w ᵥ* C.val)
    rw [add_vecMul,dotProduct_add]
  map_smul' := by
    intro c u
    apply LinearMap.ext
    intro v
    apply LinearMap.ext
    intro C
    change v ⬝ᵥ ((c • u) ᵥ* C.val) = c • (v ⬝ᵥ (u ᵥ* C.val))
    rw [smul_vecMul,dotProduct_smul]

theorem val (u v : V K) (C : E) : pairing E u v C = (u ᵥ* C.val) ⬝ᵥ v :=
  dotProduct_comm v (u ᵥ* C.val)

theorem is_regular (onto : ∀ u : V K, u ≠ 0 → Function.Surjective ((Full.rowEval u).domRestrict E)) :
    regular (pairing E) := by
  intro u hu s t e
  funext i
  obtain ⟨C,hC⟩ := onto u hu (Pi.single i 1)
  have h := DFunLike.congr_fun e C
  change u ᵥ* C.val = Pi.single i 1 at hC
  rwa [val,val,hC,single_dotProduct,single_dotProduct,one_mul,one_mul] at h

theorem seven_onto (A : Data a η S n) (h : finrank K (Rank344.Phys a η) = 7) :
    ∀ u : V K, u ≠ 0 → Function.Surjective ((Full.rowEval u).domRestrict (Rank344.Phys a η)) := by
  intro u un
  have low := Small.physical_row_cap A.win.prep A.size.le u un
  let L := (Full.rowEval u).domRestrict (Rank344.Phys a η)
  have eq := LinearMap.finrank_range_add_finrank_ker (K:=K) (V:=Rank344.Phys a η) (V₂:=V K) L
  apply LinearMap.range_eq_top.mp
  apply Submodule.eq_top_of_finrank_eq
  apply le_antisymm (Submodule.finrank_le _)
  rw [show finrank K (V K) = 4 by simp [V]]
  exact (show ∀ r t : ℕ, r+t=7 → t ≤ 3 → 4 ≤ r by intros;omega) _ _ (eq.trans h) low

theorem global_sym [IsAlgClosed K] (A : Data a η S n) (pos : 1 ≤ n)
    (h : finrank K (Rank344.Phys a η) = 7) :
    ∃ D : End K (V K), Function.Injective D ∧ ∀ C ∈ Rank344.Phys a η, ∀ u v : V K,
      (u ᵥ* C) ⬝ᵥ D v = (v ᵥ* C) ⬝ᵥ D u := by
  have local' (f) (hf : f ∈ S) : ∃ T, Local (pairing (Rank344.Phys a η)) f T := by
    obtain ⟨T,p,q⟩ := Second.has_col A hf pos
    refine ⟨T,q,?_⟩
    intro x y hx hy
    apply LinearMap.ext
    intro C
    rw [val,val]
    exact p _ C.property _ _ hx hy
  obtain ⟨D,inj,sym⟩ := extend (is_regular _ (seven_onto A h)) A.win.line A.win.live
    (fun f hf => (A.win.center f hf).1) local'
  refine ⟨D,inj,?_⟩
  intro C hC u v
  have e := DFunLike.congr_fun (sym u v) ⟨C,hC⟩
  rwa [val,val] at e

end Extend
end
end Length39
#print axioms Length39.Extend.global_sym

/-! A fourth independent full first-conductor word would give an invertible
common symmetrizer with too small an alternating quotient. -/
namespace Length39
open Matrix Module MMRank Projection44 Rank38 Square39 Moving39 Rank344 Five39 High39
noncomputable section
variable {K I : Type*} [Field K] [Fintype I]
variable {a : Square K I} {η : V K} {J : Chart K} {u : P3 K}
variable {S : Set (V K)} {f g r s : V K}
variable {R : Test K} {n : ℕ}

open High39.Last High39.Planes

theorem first_three [IsAlgClosed K] [CharZero K]
    (A : Data a η S n) (rect : RectBound K 3 33) (pos : 1 ≤ n) :
    finrank K (Rank344.D a η) ≤ 3 := by
  obtain ⟨f,hf⟩ := A.win.live
  obtain ⟨_,c,J,R,_,rd,_⟩ := A.win.center _ hf
  obtain ⟨cap,four,_⟩ := Small.first_cap rect rd A.size
  rw [Small.first_dim_scale] at cap four
  by_contra! big
  have d : finrank K (Rank344.D a η) = 4 := le_antisymm cap big
  have e := four d
  rw [Small.star_scale,LinearEquiv.finrank_map_eq] at e
  have h : finrank K (Rank344.Phys a η) = 7 := (Rank344.dim_phys _ _).trans e
  obtain ⟨D,inj,sym⟩ := Extend.global_sym A pos h
  have bound := prolong_ten _ h (Extend.seven_onto A h) D inj sym
  have lim := Second.space_bound a η A.win.prep.hη A.size
  unfold Second.Phys at lim
  exact no_symmetric_full A rect (by omega) D inj sym

end
end Length39
#print axioms Length39.first_three
