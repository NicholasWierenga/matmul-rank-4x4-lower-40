module

public import QuietCross40

@[expose] public section

/-! At most three labels are missing from a codimension-one subspace of the lifted code. -/
namespace Length39.Four
open Matrix Module MMRank Projection44 Rank38 Square39 Moving39 Rank344 Five39 High39
open High39.Last High39.Growth
noncomputable section
variable {K I : Type*} [Field K] [Fintype I]
variable {a : Square K I} {η : V K} {S : Set (V K)} {f g r s v : V K}

theorem beta_relation (a : Square K I) (hr : Fintype.card I = 39)
    (y : I → K) (zero : ∀ A, ∑ j, y j * a.toCoefficients.beta A j = 0)
    (i : I) (yi : y i ≠ 0) (same : ∀ j, y j ≠ 0 → a.U j = a.U i) : False := by
  classical
  let β := fun j => (LinearMap.proj j).comp a.toCoefficients.beta
  let α := fun j => (LinearMap.proj j).comp a.toCoefficients.alpha
  let W := fun j => a.W j - (y j / y i) • a.W i
  have eval (A B : M4 K) :
      A * B = ∑ j, (β j A * α j B) • W j := by
    let c := α i B / y i
    have h : (∑ j, (c * (y j * β j A)) • a.W i) = 0 := by
      rw [← Finset.sum_smul,← Finset.mul_sum]
      change (c * ∑ j, y j * a.toCoefficients.beta A j) • a.W i = 0
      rw [zero,mul_zero,zero_smul]
    rw [a.exact_formula,Coefficients.evaluate,← sub_zero (∑ j, (trace (a.U j * B) * trace (a.V j * A)) • a.W j),
      ← h,← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro j _
    change (α j B * β j A) • a.W j - (c * (y j * β j A)) • a.W i =
      (β j A * α j B) • (a.W j - (y j / y i) • a.W i)
    rw [smul_sub]
    congr 1
    · rw [mul_comm]
    rw [← mul_smul]
    congr 1
    by_cases e : y j = 0
    · rw [e,zero_mul,mul_zero,zero_div,mul_zero]
    have eq : α j B = α i B := by
      change trace (a.U j * B) = trace (a.U i * B)
      rw [same j e]
    rw [eq]
    unfold c
    ring
  let T := {j : I // j ≠ i}
  have reduced (A B : M4 K) :
      A * B = ∑ j : T, (β j.val A * α j.val B) • W j.val := by
    rw [eval]
    apply Finset.sum_congr_set {j | j ≠ i} _ _ (fun _ _ => rfl)
    intro j hj
    have he : j = i := by simpa using hj
    subst j
    simp [W,div_self yi]
  have low := Rank39.square_length_ge_39 (fun j : T => β j.val) (fun j => α j.val)
    (fun j => W j.val) reduced
  have hi : Fintype.card T < Fintype.card I :=
    Fintype.card_subtype_lt (p:=fun j : I => j ≠ i) (x:=i) (by simp)
  omega

theorem beta_match (a : Square K I) (hr : Fintype.card I = 39)
    (G : Set I) (same : ∀ i ∈ G, ∀ j ∈ G, a.U j = a.U i)
    (b : I → K) : ∃ B : M4 K, ∀ i ∈ G, a.toCoefficients.beta B i = b i := by
  classical
  let P : Submodule K (I → K) := Submodule.pi G (fun _ => ⊥)
  have mem : b ∈ a.toCoefficients.beta.range ⊔ P := by
    by_contra bad
    obtain ⟨L,nb,van⟩ := Submodule.exists_le_ker_of_notMem bad
    let y := fun i => L (Pi.single i 1)
    have formula (z : I → K) : ∑ i, y i * z i = L z := by
      have e : (∑ i, z i • (Pi.single i 1 : I → K)) = z := by
        ext j
        simp [Finset.sum_apply,Pi.single_apply]
      conv_rhs => rw [← e,map_sum]
      apply Finset.sum_congr rfl
      intro i _
      rw [map_smul,smul_eq_mul,mul_comm]
    have act (i : I) (h : y i ≠ 0) : i ∈ G := by
      by_contra no
      have zero : Pi.single i 1 ∈ P := by
        apply Submodule.mem_pi.mpr
        intro j hj
        have ne : j ≠ i := fun h => no (h ▸ hj)
        simp [Pi.single_eq_of_ne ne]
      exact h (van (Submodule.mem_sup_right zero))
    obtain ⟨i,hi⟩ := Function.ne_iff.mp (show y ≠ 0 from by
      intro zero
      exact nb ((formula b).symm.trans (by simp [zero])))
    refine beta_relation a hr y (fun A => (formula _).trans ?_) i hi
      (fun j hj => same i (act i hi) j (act j hj))
    exact van (Submodule.mem_sup_left ⟨_,rfl⟩)
  obtain ⟨_,⟨B,rfl⟩,x,hx,rfl⟩ := Submodule.mem_sup.mp mem
  exact ⟨B,fun i hi => by rw [Pi.add_apply,show x i = 0 from (Submodule.mem_pi.mp hx _ hi),add_zero]⟩


variable {G : Set I}

theorem split (same : High39.Last.Class a η G) (rect : RectBound K 3 33) [Infinite K] (prep : Prepared a η) (hr : Fintype.card I = 39)
    (i : I) (hi : i ∈ G) : (∀ j ∈ G, a.U j = a.U i) ∨ G.ncard ≤ 2 := by
  by_cases all : ∀ j ∈ G, a.U j = a.U i
  · exact Or.inl all
  right
  push Not at all
  obtain ⟨j,hj,hne⟩ := all
  obtain ⟨u,hu⟩ := a.exists_normalizing_row η prep.hη prep.h1
  have hp : pts a η i ≠ 0 := by
    intro h
    have h' := hu i
    rw [show a.U i *ᵥ η = 0 from h,dotProduct_zero] at h'
    exact zero_ne_one h'
  let L := Submodule.span K {pts a η i}
  have col (k) (hk : k ∈ G) (hne : a.U k ≠ a.U i) :
      (a.U k).transpose ∈ matricesInto (S := Fin 4) L ∧
      (a.U i).transpose ∈ matricesInto (S := Fin 4) L := by
    have h := same.columns hk hi
    have pair := prep.hdir k i (by
      intro r s
      rw [show a.U k *ᵥ η = a.U i *ᵥ η from h,mul_comm])
    exact common_columns _ _ η _ hp h rfl hne pair
  have cols : ∀ k ∈ G, (a.U k).transpose ∈ matricesInto (S := Fin 4) L := by
    intro k hk
    by_cases he : a.U k = a.U i
    · rw [he]; exact (col j hj hne).2
    exact (col k hk he).1

  exact line_two a rect prep.hn hr.le G L (finrank_span_singleton hp) cols


open scoped Classical
variable {E L : Submodule K (I → K)}

theorem missing [Infinite K] (rect : RectBound K 3 33) (p : Prepared a η)
    (hr : Fintype.card I = 39) (tr : Triples a η)
    (base : B0 a η ≤ L) (sub : E ≤ L) (near : finrank K L ≤ finrank K E + 1) :
    {i | ¬active E i}.ncard ≤ 3 := by
  let H := {i | ¬active E i}
  rcases H.eq_empty_or_nonempty with blank|⟨i,hi⟩
  · change H.ncard ≤ 3
    rw [blank,Set.ncard_empty];omega
  let P := L ⊓ (LinearMap.proj i : (I → K) →ₗ[K] K).ker
  have le : E ≤ P := fun x hx => ⟨sub hx,show x i = 0 from by_contra
    (fun ne => hi ⟨x,hx,ne⟩)⟩
  obtain ⟨y,hy,yn⟩ := all_active p i
  have lt : P < L := lt_of_le_not_ge inf_le_left (fun back => yn (back (base hy)).2)
  have low := Submodule.finrank_lt_finrank_of_lt lt
  have eq := Submodule.eq_of_le_of_finrank_le le (by omega)
  have nz : a.rotate.toCoefficients.NonzeroTerms := fun j =>
    ⟨(p.hn j).2.1,(p.hn j).2.2,(p.hn j).1⟩
  apply proportional_three a.rotate rect nz hr H (a.V i)
  intro j hj
  let c := y j / y i
  have rel (B : M4 K) : a.toCoefficients.beta B j = c * a.toCoefficients.beta B i := by
    obtain ⟨x,hx,xi,xj,_⟩ := tr i j j B
    have inP : x - (x i / y i) • y ∈ P := by
      refine ⟨base (Submodule.sub_mem _ hx (Submodule.smul_mem _ _ hy)),?_⟩
      change x i - x i / y i * y i = 0
      rw [div_mul_cancel₀ _ yn,sub_self]
    have good : x j - (x i / y i) * y j = 0 := by_contra
      (fun h => hj ⟨_,eq.ge inP,h⟩)
    rw [← xi,← xj,sub_eq_zero.mp good]
    unfold c
    ring
  refine ⟨c,?_⟩
  change a.V j = c • a.V i
  ext s t
  have h : trace (a.V j * Matrix.single t s 1) = c * trace (a.V i * Matrix.single t s 1) :=
    rel (Matrix.single t s 1)
  simpa [trace,Matrix.mul_apply,Matrix.single_apply,ite_and] using h

theorem class_size [Infinite K] (rect : RectBound K 3 33) (p : Prepared a η)
    (hr : Fintype.card I = 39) (tr : Triples a η)
    (base : B0 a η ≤ L) (sub : E ≤ L) (near : finrank K L ≤ finrank K E + 1)
    (i : I) (live : active E i) (same : High39.Last.Class a η (coordinateComponent E i)) :
    (coordinateComponent E i).ncard ≤
      2 * finrank K (coordinateSection K E (coordinateComponent E i)) := by
  let G := coordinateComponent E i
  let P := coordinateProjection K G
  have nz := Submodule.one_le_finrank_iff.mpr (component_ne live)
  rcases split same rect p hr i (mem_coordinateComponent_self E i) with all|low
  case inr => exact low.trans (Nat.mul_le_mul_left 2 nz)
  by_cases large : 2 ≤ finrank K (coordinateSection K E G)
  · have hi := multiplicity39 a η p.hn p.hη p.h1 hr G _ all
    change G.ncard ≤ 2 * finrank K (coordinateSection K E G)
    omega
  have bound : finrank K (L.map P) ≤ 2 := by
    have h := window_cap sub near P
    have eq : E.map P = coordinateSection K E G :=
      coordinateProjection_map_eq_section E _ (coordinateComponent_stable E i)
    rw [eq] at h
    omega
  let T := coordinateRestriction (L.map P) G
  have onto : Function.Surjective T := by
    intro b
    let d := fun j => if h : j ∈ G then b ⟨j,h⟩ else 0
    obtain ⟨B,hB⟩ := beta_match a hr G (fun j hj k hk => (all _ hk).trans (all _ hj).symm) d
    refine ⟨⟨_,project_beta tr base G (Or.inl bound) B⟩,?_⟩
    funext j
    change P (a.toCoefficients.beta B) j.val = b j
    simp [P,j.property,hB _ j.property,d]
  have low := LinearMap.finrank_le_finrank_of_surjective onto
  rw [Module.finrank_fintype_fun_eq_card,Set.fintypeCard_eq_ncard] at low
  exact (low.trans bound).trans (Nat.mul_le_mul_left 2 nz)


theorem proper_count [Infinite K] (rect : RectBound K 3 33) (p : Prepared a η)
    (hr : Fintype.card I = 39) (tr : Triples a η) (base : B0 a η ≤ L)
    (near : finrank K L ≤ finrank K (conductor L (Rank344.M a η)) + 1)
    (small : finrank K L ≤ 17) (proper : Rank344.M a η * conductor L (Rank344.M a η) < L) :
    False := by
  let M := Rank344.M a η
  let E := M * conductor L M
  have inc : conductor L M ≤ E := le_mul_of_one_mem _ _ p.h1
  have cap : finrank K L ≤ finrank K E + 1 :=
    near.trans (Nat.add_le_add_right (Submodule.finrank_mono inc) 1)
  have hi : finrank K E < finrank K L := Submodule.finrank_lt_finrank_of_lt proper
  have same (i : I) : High39.Last.Class a η (coordinateComponent E i) := by
    apply class_of_rank p.h1
    apply (saturated_component_restriction_finrank_le M L p.h1 i).trans
    change finrank K E - finrank K (conductor L M) + 1 ≤ 1
    change finrank K L ≤ finrank K (conductor L M) + 1 at near
    omega
  let H := {i | active E i}
  let C := Set.range (coordinateComponent E)
  let _ : Fintype C := Fintype.ofFinite _
  let G := fun c : C => c.val ∩ H
  let W := Σ c : C, ↥(G c)
  let F : H → W := fun i =>
    ⟨⟨_,i.val,rfl⟩,⟨i.val,mem_coordinateComponent_self E i.val,i.property⟩⟩
  have inj : Function.Injective F := fun _ _ h =>
    Subtype.ext (congrArg (fun w : W => w.2.val) h)
  have lo := Fintype.card_le_of_injective F inj
  unfold W at lo
  rw [Fintype.card_sigma,Set.fintypeCard_eq_ncard] at lo
  have lim : (∑ c : C, Fintype.card ↥(G c)) ≤
      ∑ c : C, 2 * finrank K (coordinateSection K E c.val) := by
    apply Finset.sum_le_sum
    rintro ⟨_,i,rfl⟩ _
    rw [Set.fintypeCard_eq_ncard]
    change (coordinateComponent E i ∩ H).ncard ≤
      2 * finrank K (coordinateSection K E (coordinateComponent E i))
    rcases (coordinateComponent E i ∩ H).eq_empty_or_nonempty with blank|⟨j,hj,live⟩
    · rw [blank,Set.ncard_empty];omega
    have eq := (coordinateComponent_eq_or_disjoint E i j).resolve_right (fun h =>
      Set.disjoint_left.mp h hj (mem_coordinateComponent_self E j))
    rw [eq]
    exact (Set.ncard_le_ncard Set.inter_subset_left).trans
      (class_size rect p hr tr base proper.le cap j live (same j))
  rw [← Finset.mul_sum,sum_finrank_coordinateComponents] at lim
  have miss : Hᶜ.ncard ≤ 3 := missing rect p hr tr base proper.le cap
  have total := H.ncard_add_ncard_compl
  rw [Nat.card_eq_fintype_card,hr] at total
  omega

end
end Length39.Four
