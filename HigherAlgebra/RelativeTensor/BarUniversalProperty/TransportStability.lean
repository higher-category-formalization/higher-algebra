module

public import HigherAlgebra.Fibrations.Pushforwards
public import HigherAlgebra.Limits.SeparateColimits
public import HigherAlgebra.RelativeTensor.BarUniversalProperty.ColimitDatum
import HigherAlgebra.Fibrations.FiberMaps
import HigherAlgebra.Quasicategory.EdgeTransportHomotopy
import HigherAlgebra.RelativeTensor.BarUniversalProperty.ColimitDatumExistence

/-!
# Two-sided bar constructions as coCartesian fibrations

Let `q : X ⟶ N(Δᵒᵖ)` be a coCartesian fibration with functors `m : X₀ ⟶ M`, `c : X₁ ⟶ C` and `k : X₀
⟶ N`. A decomposition of the fiber `Xₙ` is an equivalence `M × Cⁿ × N ≃ Xₙ` whose coordinates are
`m` at the vertex `0`, `c` at the edges `{j, j + 1}` and `k` at the vertex `n` of `[n]`
(`IsBarDecomposition`). Suppose that `m`, `c` and `k` are compatible with actions of `C` on `M` and
`N` and with a multiplication on `C` that preserve `𝒦`-indexed colimits separately in each variable
(`HasBarActions`).

Then the transport functors preserve the functors that preserve colimits separately in each
variable. For an interval `a ≤ b` in `[n]`, the value of `c` at `{a, b}` is the product of the
factors `a + 1, …, b`. The coordinates of the transport along `f : [l] ⟶ [n]` are therefore products
over the consecutive intervals with the end points `f 0 ≤ ⋯ ≤ f l`. Hence the fibrations `q` have
the universal comparison data of `IsColimitComparisonDatum`
(`exists_colimitComparisonDatum_of_hasBarActions`). -/

@[expose] public section

open CategoryTheory CartesianMonoidalCategory Limits MonoidalCategory Opposite SSet
open HigherAlgebra.Fibrations HigherAlgebra.Limits HigherAlgebra.Quasicategory HigherToposTheory
open HigherToposTheory.IndAmbient
open HigherToposTheory.ColimitPreservingBifunctors (PreservesColimitsSeparatelyIndexedBy)
open HigherToposTheory.PresentableFibrations (strictFiber)
open SimplexCategory (δ σ mkOfLe mkOfSucc mkOfLeComp)
open scoped Simplicial

universe u

namespace HigherAlgebra.RelativeTensor.BarUniversalProperty

/-- The object `[n]` of `N(Δᵒᵖ)`. -/
noncomputable abbrev deltaVertex (n : ℕ) : (nerve (AsSmall.{u} SimplexCategoryᵒᵖ)) _⦋0⦌ :=
  ComposableArrows.mk₀ (AsSmall.up.obj (op ⦋n⦌))

/-- The inclusion of the vertex `i` of `[n]`. -/
abbrev vertexMap {n : ℕ} (i : Fin (n + 1)) : ⦋0⦌ ⟶ ⦋n⦌ := SimplexCategory.const ⦋0⦌ ⦋n⦌ i

variable {X : SSet.{u}} (q : X ⟶ nerve (AsSmall.{u} SimplexCategoryᵒᵖ))

/-- The functor `T` between the fibers over `[n]` and `[l]` is a transport along `f : [l] ⟶ [n]`. -/
def IsTransport {l n : ℕ} (f : ⦋l⦌ ⟶ ⦋n⦌)
    (T : strictFiber q (deltaVertex n) ⟶ strictFiber q (deltaVertex l)) : Prop :=
  ∃ H, IsEdgeTransport q (nerve.edgeMk (AsSmall.up.map f.op)) T H

variable {q}

namespace IsTransport

/-- Every morphism of the simplex category has a transport functor. -/
theorem exists_isTransport (hq : IsCocartesianFibration q) {l n : ℕ} (f : ⦋l⦌ ⟶ ⦋n⦌) :
    ∃ T, IsTransport q f T := exists_isEdgeTransport hq _

/-- Transport functors compose. -/
theorem comp (hq : IsCocartesianFibration q) {k l n : ℕ} {f : ⦋l⦌ ⟶ ⦋n⦌} {g : ⦋k⦌ ⟶ ⦋l⦌} {T T'}
    (h : IsTransport q f T) (h' : IsTransport q g T') {f' : ⦋k⦌ ⟶ ⦋n⦌} (hf : g ≫ f = f') :
    IsTransport q f' (T ≫ T') := by
  have := ((isCocartesianFibration_iff_exists_isCocartesianEdge _).1 hq).1
  obtain ⟨_, h⟩ := h
  obtain ⟨_, h'⟩ := h'
  refine h.exists_comp ((nerve.nonempty_compStruct_iff _ _ _).2 ?_).some h'
  rw [← Functor.map_comp, ← op_comp, hf]

/-- The transport functor of a morphism is unique up to homotopy. -/
theorem areHomotopic (hq : IsCocartesianFibration q) {l n : ℕ} {f : ⦋l⦌ ⟶ ⦋n⦌} {T T'}
    (h : IsTransport q f T) (h' : IsTransport q f T') : AreHomotopic T T' :=
  h.choose_spec.areHomotopic hq h'.choose_spec

/-- Let `φ` be a map of coCartesian fibrations over the nerve of `G` that preserves coCartesian
edges. The transport along `f`, followed by `φ` and by the transport along `g₀`, is a pushforward
along the composite of `G f` and `g₀`. -/
theorem isPushforward {X E : SSet.{u}} {A : Type u} [SmallCategory A]
    {q : X ⟶ nerve (AsSmall.{u} SimplexCategoryᵒᵖ)} {r : E ⟶ nerve A}
    (hr : IsCocartesianFibration r)
    {G : AsSmall.{u} SimplexCategoryᵒᵖ ⥤ A} {φ : X ⟶ E} (w : φ ≫ r = q ≫ nerveMap G)
    (hφ : ∀ d : (Δ[1] : SSet.{u}) ⟶ X, IsCocartesianEdge q d → IsCocartesianEdge r (d ≫ φ))
    {ψ : ∀ n, strictFiber q (deltaVertex n) ⟶
      strictFiber r (ComposableArrows.mk₀ (G.obj (AsSmall.up.obj (op ⦋n⦌))))}
    (hψ : ∀ n, ψ n ≫ pullback.fst _ _ = pullback.fst _ _ ≫ φ) {l n : ℕ} {f : ⦋l⦌ ⟶ ⦋n⦌} {T}
    (hT : IsTransport q f T) {a : A} {g₀ : G.obj (AsSmall.up.obj (op ⦋l⦌)) ⟶ a} {g}
    (hg : G.map (AsSmall.up.map f.op) ≫ g₀ = g) {T₀ H₀}
    (h₀ : IsEdgeTransport r (nerve.edgeMk g₀) T₀ H₀) :
    IsPushforward r (nerve.edgeMk g) (ψ n) (T ≫ ψ l ≫ T₀) := by
  obtain ⟨H, hT⟩ := hT
  have h := (IsPushforward.of_isEdgeTransport_comp hr w hφ (e' := nerve.edgeMk
    (G.map (AsSmall.up.map f.op))) (ComposableArrows.ext₁ rfl rfl (by
      change G.map (AsSmall.up.map f.op) = 𝟙 _ ≫ G.map (AsSmall.up.map f.op) ≫ 𝟙 _
      simp)) (hψ n) (hψ l) hT).comp hr ((nerve.nonempty_compStruct_iff _ _ _).2 hg).some
    (.of_isEdgeTransport h₀ _)
  exact (congrArg _ (Category.assoc T (ψ l) T₀)).mp h

end IsTransport

variable {M C N : SSet.{u}}

variable (q) in
/-- The functors `m`, `c` and `k` are compatible with actions and with a multiplication that
preserve `𝒦`-indexed colimits separately in each variable, and `c` is constant on degenerate edges.
In the actions, `c` is composed with a functor `w` from `C` to another quasicategory that preserves
`𝒦`-indexed colimits. -/
structure HasBarActions (𝒦 : ObjectProperty SSet.{u}) (m : strictFiber q (deltaVertex 0) ⟶ M)
    (c : strictFiber q (deltaVertex 1) ⟶ C) (k : strictFiber q (deltaVertex 0) ⟶ N) : Prop where
  left : ∃ (C' : SSet.{u}) (_ : C'.Quasicategory) (w : C ⟶ C') (A : M ⊗ C' ⟶ M),
    PreservesColimitsIndexedBy 𝒦 w ∧ PreservesColimitsSeparatelyIndexedBy 𝒦 A ∧
    ∀ T₀ T₁, IsTransport q (vertexMap 0) T₀ → IsTransport q (vertexMap 1) T₁ →
      AreHomotopic (T₁ ≫ m) (lift (T₀ ≫ m) (c ≫ w) ≫ A)
  right : ∃ (C' : SSet.{u}) (_ : C'.Quasicategory) (w : C ⟶ C') (A : C' ⊗ N ⟶ N),
    PreservesColimitsIndexedBy 𝒦 w ∧ PreservesColimitsSeparatelyIndexedBy 𝒦 A ∧
    ∀ T₀ T₁, IsTransport q (vertexMap 0) T₀ → IsTransport q (vertexMap 1) T₁ →
      AreHomotopic (T₀ ≫ k) (lift (c ≫ w) (T₁ ≫ k) ≫ A)
  mul : ∃ A : C ⊗ C ⟶ C, PreservesColimitsSeparatelyIndexedBy 𝒦 A ∧
    ∀ T₀ T₁ T₂, IsTransport q (δ 0) T₀ → IsTransport q (δ 1) T₁ → IsTransport q (δ 2) T₂ →
      AreHomotopic (T₁ ≫ c) (lift (T₂ ≫ c) (T₀ ≫ c) ≫ A)
  unit : ∃ z : C _⦋0⦌, ∀ T, IsTransport q (σ 0) T → AreHomotopic (T ≫ c) (SSet.const z)

/-- The functor `e` from a product of `n + 2` factors is an equivalence whose coordinates are `m` at
the vertex `0`, `c` at the edges `{j, j + 1}` and `k` at the vertex `n`, up to equivalences. -/
structure IsBarDecomposition (m : strictFiber q (deltaVertex 0) ⟶ M)
    (c : strictFiber q (deltaVertex 1) ⟶ C) (k : strictFiber q (deltaVertex 0) ⟶ N) {n : ℕ}
    {Y : ULift.{u} (Fin (n + 2)) → SSet.{u}} (e : ∏ᶜ Y ⟶ strictFiber q (deltaVertex n)) : Prop where
  categoricalEquivalences : categoricalEquivalences e
  left : ∀ T, IsTransport q (vertexMap 0) T → IsCoordinate e ⟨0⟩ (T ≫ m)
  middle : ∀ (j : Fin n) T, IsTransport q (mkOfSucc j) T →
    IsCoordinate e ⟨j.succ.castSucc⟩ (T ≫ c)
  right : ∀ T, IsTransport q (vertexMap (Fin.last n)) T →
    IsCoordinate e ⟨Fin.last (n + 1)⟩ (T ≫ k)

variable {𝒦 : ObjectProperty SSet.{u}} {m : strictFiber q (deltaVertex 0) ⟶ M}
  {c : strictFiber q (deltaVertex 1) ⟶ C} {k : strictFiber q (deltaVertex 0) ⟶ N} {n : ℕ}
  {Y : ULift.{u} (Fin (n + 2)) → SSet.{u}} {e : ∏ᶜ Y ⟶ strictFiber q (deltaVertex n)}

/-! ### The coordinates of a transport -/

private theorem up_eq_iff {l : ℕ} {s : ULift.{u} (Fin l)} {i : Fin l} :
    s = ⟨i⟩ ↔ s.down.1 = i.1 := ULift.ext_iff.trans Fin.ext_iff

private theorem inVariables_action {J : Type u} {Y : J → SSet.{u}} {A A₁ A₂ B B' Z : SSet.{u}}
    [B.Quasicategory] [B'.Quasicategory] [Z.Quasicategory] {e : ∏ᶜ Y ⟶ A} {S : A ⟶ A₁}
    {T : A ⟶ A₂} {T₁ : A₁ ⟶ A₂} {h : A₂ ⟶ Z} {f : A₁ ⟶ B} {f' : A₁ ⟶ B'} {m : B ⊗ B' ⟶ Z}
    (hm : PreservesColimitsSeparatelyIndexedBy 𝒦 m) (H : AreHomotopic T (S ≫ T₁))
    (H' : AreHomotopic (T₁ ≫ h) (lift f f' ≫ m)) {I I' I'' : Set J}
    (d : PreservesColimitsInVariables 𝒦 e I (S ≫ f))
    (d' : PreservesColimitsInVariables 𝒦 e I' (S ≫ f')) (hI : ∀ s ∈ I, s ∉ I')
    (hI' : ∀ s, s ∈ I'' ↔ s ∈ I ∨ s ∈ I') :
    PreservesColimitsInVariables 𝒦 e I'' (T ≫ h) := by
  obtain rfl : I'' = I ∪ I' := Set.ext hI'
  refine (d.lift_comp d' (Set.disjoint_left.2 fun s ↦ hI s) hm).of_areHomotopic ?_
  rw [← comp_lift_assoc]
  refine ((H.comp_right h).trans ?_).symm
  rw [Category.assoc]
  exact H'.comp_left S

section

variable [M.Quasicategory] [C.Quasicategory] [N.Quasicategory]
  [∀ s, (Y s).Quasicategory] (hq : IsCocartesianFibration q) (B : HasBarActions q 𝒦 m c k)
  (he : IsBarDecomposition m c k e)

include hq B he

omit [M.Quasicategory] [N.Quasicategory] in
/-- The value of `c` at the edge `{a, b}` of `[n]` depends on the variables `a + 1, …, b`. -/
private theorem inVariables_interval (b : Fin (n + 1)) : ∀ (a : Fin (n + 1)) (hab : a ≤ b) (T),
    IsTransport q (mkOfLe a b hab) T →
      PreservesColimitsInVariables 𝒦 e {s | a.1 < s.down.1 ∧ s.down.1 ≤ b.1} (T ≫ c) := by
  have unit (a : Fin (n + 1)) (T) (hT : IsTransport q (mkOfLe a a le_rfl) T) :
      PreservesColimitsInVariables 𝒦 e {s | a.1 < s.down.1 ∧ s.down.1 ≤ a.1} (T ≫ c) := by
    obtain ⟨z, hz⟩ := B.unit
    obtain ⟨T₁, h₁⟩ := IsTransport.exists_isTransport hq (vertexMap a)
    obtain ⟨T₂, h₂⟩ := IsTransport.exists_isTransport hq (σ (0 : Fin 1))
    have H := hT.areHomotopic hq (h₁.comp hq h₂ (by
      ext i : 3; fin_cases i <;> rfl))
    convert PreservesColimitsInVariables.of_const (𝒦 := 𝒦) (e := e) (z := z)
      ((H.comp_right c).trans ?_) using 1
    · exact Set.eq_empty_of_forall_notMem fun s hs ↦ (hs.1.trans_le hs.2).false
    · simpa only [Category.assoc, SSet.comp_const] using (hz T₂ h₂).comp_left T₁
  induction b using Fin.induction with
  | zero =>
    intro a hab T hT
    obtain rfl : a = 0 := Fin.le_zero_iff.1 hab
    exact unit _ T hT
  | succ b ih =>
    intro a hab T hT
    obtain rfl | hab' := hab.eq_or_lt
    · exact unit _ T hT
    replace hab' : a ≤ b.castSucc := Fin.le_castSucc_iff.2 hab'
    obtain ⟨A, hA, hc⟩ := B.mul
    obtain ⟨S, hS⟩ := IsTransport.exists_isTransport hq
      (mkOfLeComp a b.castSucc b.succ hab' b.castSucc_lt_succ.le)
    obtain ⟨T₀, h₀⟩ := IsTransport.exists_isTransport hq (δ (0 : Fin 3))
    obtain ⟨T₁, h₁⟩ := IsTransport.exists_isTransport hq (δ (1 : Fin 3))
    obtain ⟨T₂, h₂⟩ := IsTransport.exists_isTransport hq (δ (2 : Fin 3))
    have d₀ := (he.middle b (S ≫ T₀) (hS.comp hq h₀ (by
      ext i : 3; fin_cases i <;> rfl))).preservesColimitsInVariables (𝒦 := 𝒦)
    have d₂ := ih a hab' (S ≫ T₂) (hS.comp hq h₂ (by ext i : 3; fin_cases i <;> rfl))
    have H := hT.areHomotopic hq (hS.comp hq h₁ (by ext i : 3; fin_cases i <;> rfl))
    have := Fin.le_def.1 hab'
    refine inVariables_action hA H (hc T₀ T₁ T₂ h₀ h₁ h₂) (by simpa only [Category.assoc] using d₂)
      (by simpa only [Category.assoc] using d₀) (fun s hs ↦ ?_) fun s ↦ ?_ <;>
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, up_eq_iff, Fin.val_succ,
      Fin.val_castSucc] at * <;> omega

omit [N.Quasicategory] in
/-- The value of `m` at the vertex `b` of `[n]` depends on the variables `0, …, b`. -/
private theorem inVariables_left (b : Fin (n + 1)) : ∀ T, IsTransport q (vertexMap b) T →
    PreservesColimitsInVariables 𝒦 e {s | s.down.1 ≤ b.1} (T ≫ m) := by
  induction b using Fin.induction with
  | zero =>
    intro T hT
    convert (he.left T hT).preservesColimitsInVariables (𝒦 := 𝒦) using 1
    ext s
    simp [up_eq_iff]
  | succ b ih =>
    intro T hT
    obtain ⟨C', _, w, A, hw, hA, hc⟩ := B.left
    obtain ⟨S, hS⟩ := IsTransport.exists_isTransport hq (mkOfSucc b)
    obtain ⟨T₀, h₀⟩ := IsTransport.exists_isTransport hq (vertexMap 0)
    obtain ⟨T₁, h₁⟩ := IsTransport.exists_isTransport hq (vertexMap 1)
    have d₀ := ih (S ≫ T₀) (hS.comp hq h₀ rfl)
    have d₁ := ((he.middle b S hS).preservesColimitsInVariables (𝒦 := 𝒦)).comp_right hw
    refine inVariables_action hA (hT.areHomotopic hq (hS.comp hq h₁ rfl)) (hc T₀ T₁ h₀ h₁)
      (by simpa only [Category.assoc] using d₀) (by simpa only [Category.assoc] using d₁)
      (fun s hs ↦ ?_) fun s ↦ ?_ <;>
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, up_eq_iff, Fin.val_succ,
      Fin.val_castSucc] at * <;> omega

omit [M.Quasicategory] in
/-- The value of `k` at the vertex `a` of `[n]` depends on the variables `a + 1, …, n + 1`. -/
private theorem inVariables_right (a : Fin (n + 1)) : ∀ T, IsTransport q (vertexMap a) T →
    PreservesColimitsInVariables 𝒦 e {s | a.1 < s.down.1} (T ≫ k) := by
  induction a using Fin.reverseInduction with
  | last =>
    intro T hT
    convert (he.right T hT).preservesColimitsInVariables (𝒦 := 𝒦) using 1
    ext s
    have := s.down.2
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, up_eq_iff, Fin.val_last]
    omega
  | cast a ih =>
    intro T hT
    obtain ⟨C', _, w, A, hw, hA, hc⟩ := B.right
    obtain ⟨S, hS⟩ := IsTransport.exists_isTransport hq (mkOfSucc a)
    obtain ⟨T₀, h₀⟩ := IsTransport.exists_isTransport hq (vertexMap 0)
    obtain ⟨T₁, h₁⟩ := IsTransport.exists_isTransport hq (vertexMap 1)
    have d₁ := ih (S ≫ T₁) (hS.comp hq h₁ rfl)
    have d₀ := ((he.middle a S hS).preservesColimitsInVariables (𝒦 := 𝒦)).comp_right hw
    refine inVariables_action hA (hT.areHomotopic hq (hS.comp hq h₀ rfl)) (hc T₀ T₁ h₀ h₁)
      (by simpa only [Category.assoc] using d₀) (by simpa only [Category.assoc] using d₁)
      (fun s hs ↦ ?_) fun s ↦ ?_ <;>
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, up_eq_iff, Fin.val_succ,
      Fin.val_castSucc] at * <;> omega

end

/-! ### Stability -/

/-- The variables on which the coordinate `t` of the transport along `f` depends. -/
private def block {l n : ℕ} (f : ⦋l⦌ ⟶ ⦋n⦌) (t : ULift.{u} (Fin (l + 2))) :
    Set (ULift.{u} (Fin (n + 2))) :=
  {s | (∀ (i : ℕ) (hi : i < l + 1), i < t.down.1 → (f.toOrderHom ⟨i, hi⟩).1 < s.down.1) ∧
    ∀ (i : ℕ) (hi : i < l + 1), t.down.1 ≤ i → s.down.1 ≤ (f.toOrderHom ⟨i, hi⟩).1}

private theorem exists_mem_block {l n : ℕ} (f : ⦋l⦌ ⟶ ⦋n⦌) (s : ULift.{u} (Fin (n + 2))) :
    ∃ t : ULift.{u} (Fin (l + 2)), s ∈ block f t ∧ ∀ t', t' ≠ t → s ∉ block f t' := by
  have H : ∃ t : ℕ, ∀ hi : t < l + 1, s.down.1 ≤ (f.toOrderHom ⟨t, hi⟩).1 :=
    ⟨l + 1, fun h ↦ (h.false).elim⟩
  classical
  have ht : Nat.find H < l + 2 := (Nat.find_min' H fun h ↦ (h.false).elim).trans_lt (by omega)
  have hf {i i' : ℕ} (hi' : i' < l + 1) (h : i ≤ i') :
      (f.toOrderHom ⟨i, h.trans_lt hi'⟩).1 ≤ (f.toOrderHom ⟨i', hi'⟩).1 :=
    f.toOrderHom.monotone (Fin.mk_le_mk.2 h)
  have lt {i : ℕ} (hi : i < l + 1) (h : i < Nat.find H) : (f.toOrderHom ⟨i, hi⟩).1 < s.down.1 := by
    have := Nat.find_min H h
    push Not at this
    exact this.2
  refine ⟨⟨⟨Nat.find H, ht⟩⟩, ⟨fun i hi h ↦ lt hi h, fun i hi h ↦
    (Nat.find_spec H (h.trans_lt hi)).trans (hf hi h)⟩, fun t' h ⟨h₁, h₂⟩ ↦ ?_⟩
  rcases lt_trichotomy t'.down.1 (Nat.find H) with h' | h' | h'
  · have hl : t'.down.1 < l + 1 := by omega
    exact (lt hl h').not_ge (h₂ _ hl le_rfl)
  · exact h (up_eq_iff.2 h')
  · have hl : Nat.find H < l + 1 := by omega
    exact (h₁ _ hl h').not_ge (Nat.find_spec H hl)

/-- The transport functors preserve the functors that preserve colimits separately in each
variable. -/
theorem carriesToColimits_of_isTransport [M.Quasicategory] [C.Quasicategory] [N.Quasicategory]
    {ι : Type u} {K : ι → SSet.{u}} (hq : IsCocartesianFibration q)
    (B : HasBarActions q (fun S ↦ ∃ i, S = K i) m c k) {l n : ℕ} {f : ⦋l⦌ ⟶ ⦋n⦌}
    {T : strictFiber q (deltaVertex n) ⟶ strictFiber q (deltaVertex l)} (hT : IsTransport q f T)
    {Y : ULift.{u} (Fin (n + 2)) → SSet.{u}} [∀ s, (Y s).Quasicategory]
    {e : ∏ᶜ Y ⟶ strictFiber q (deltaVertex n)} (he : IsBarDecomposition m c k e)
    {Y' : ULift.{u} (Fin (l + 2)) → SSet.{u}} [∀ s, (Y' s).Quasicategory]
    {e' : ∏ᶜ Y' ⟶ strictFiber q (deltaVertex l)} (he' : IsBarDecomposition m c k e')
    {E : SSet.{u + 1}} [E.Quasicategory]
    {F : (SSet.uliftFunctor.{u + 1, u}).obj (strictFiber q (deltaVertex l)) ⟶ E}
    (hF : CarriesToColimits (universeLiftDiagrams.{u, u + 1} (separateColimitDiagrams K e')) F) :
    CarriesToColimits (universeLiftDiagrams.{u, u + 1} (separateColimitDiagrams K e))
      ((SSet.uliftFunctor.{u + 1, u}).map T ≫ F) := by
  have := quasicategory_fiber hq
  have mono {i j : Fin (l + 1)} (h : i ≤ j) : (f.toOrderHom i).1 ≤ (f.toOrderHom j).1 :=
    f.toOrderHom.monotone h
  refine carriesToColimits_of_preservesColimitsInVariables he'.categoricalEquivalences (block f)
    (fun ⟨t⟩ ↦ ?_) (exists_mem_block f) hF
  induction t using Fin.cases with
  | zero =>
    obtain ⟨S, hS⟩ := IsTransport.exists_isTransport hq (vertexMap (0 : Fin (l + 1)))
    refine ⟨M, ‹_›, S ≫ m, he'.left S hS, ?_⟩
    have d := inVariables_left hq B he (f.toOrderHom 0) (T ≫ S) (hT.comp hq hS rfl)
    rw [Category.assoc] at d
    convert d using 1
    ext s
    exact ⟨fun h ↦ h.2 0 (by omega) le_rfl, fun h ↦ ⟨fun i _ hi ↦ (Nat.not_lt_zero i hi).elim,
      fun i _ _ ↦ h.trans (mono (Fin.zero_le _))⟩⟩
  | succ t =>
    induction t using Fin.lastCases with
    | last =>
      obtain ⟨S, hS⟩ := IsTransport.exists_isTransport hq (vertexMap (Fin.last l))
      refine ⟨N, ‹_›, S ≫ k, he'.right S hS, ?_⟩
      have d := inVariables_right hq B he (f.toOrderHom (Fin.last l)) (T ≫ S) (hT.comp hq hS rfl)
      rw [Category.assoc] at d
      convert d using 1
      ext s
      exact ⟨fun h ↦ h.1 l (by omega) (Nat.lt_succ_self l), fun h ↦
        ⟨fun i _ _ ↦ (mono (Fin.le_last _)).trans_lt h, fun i hi h' ↦ (hi.not_ge h').elim⟩⟩
    | cast j =>
      obtain ⟨S, hS⟩ := IsTransport.exists_isTransport hq (mkOfSucc j)
      refine ⟨C, ‹_›, S ≫ c, he'.middle j S hS, ?_⟩
      have d := inVariables_interval hq B he (f.toOrderHom j.succ) (f.toOrderHom j.castSucc)
        (f.toOrderHom.monotone j.castSucc_lt_succ.le) (T ≫ S) (hT.comp hq hS (by
          ext i : 3; fin_cases i <;> rfl))
      rw [Category.assoc] at d
      convert d using 1
      ext s
      exact ⟨fun h ↦ ⟨h.1 j (by omega) (Nat.lt_succ_self _), h.2 (j + 1) (by omega) le_rfl⟩,
        fun h ↦ ⟨fun i _ hi ↦ (mono (Fin.le_def.2 (Nat.le_of_lt_succ hi))).trans_lt h.1,
          fun i _ hi ↦ h.2.trans (mono (Fin.le_def.2 hi))⟩⟩

/-! ### The comparison datum -/

variable {W : ∀ n : ℕ, ULift.{u} (Fin (n + 2)) → SSet.{u}}

/-- The diagrams in the fiber over `s` that are colimit diagrams in one variable, for all
decompositions of the fiber that satisfy `P`. -/
noncomputable def barDiagrams {ι : Type u} (K : ι → SSet.{u})
    (P : ∀ n, (∏ᶜ W n ⟶ strictFiber q (deltaVertex n)) → Prop)
    (s : (nerve (AsSmall.{u} SimplexCategoryᵒᵖ)) _⦋0⦌) : DiagramCollection (strictFiber q s) :=
  ⋃ a : Σ n, { e : ∏ᶜ W n ⟶ strictFiber q (deltaVertex n) // P n e } × PLift (deltaVertex n = s),
    a.2.2.down ▸ separateColimitDiagrams K a.2.1.1

/-- A functor carries the diagrams of `barDiagrams` to colimit diagrams if and only if it preserves
colimits separately in each variable for all decompositions that satisfy `P`. -/
theorem carriesToColimits_barDiagrams_iff {ι : Type u} {K : ι → SSet.{u}}
    {P : ∀ n, (∏ᶜ W n ⟶ strictFiber q (deltaVertex n)) → Prop} {Z : SSet.{u}}
    {F : strictFiber q (deltaVertex n) ⟶ Z} :
    CarriesToColimits (barDiagrams K P (deltaVertex n)) F ↔
      ∀ e, P n e → ∀ (s : ULift.{u} (Fin (n + 2))) (x : ∀ j, (W n j) _⦋0⦌),
        PreservesColimitsIndexedBy (fun S ↦ ∃ i, S = K i) (factorInclusion x s ≫ e ≫ F) := by
  simp only [← carriesToColimits_separateColimitDiagrams_iff]
  refine ⟨fun H e he S p hp ↦ H p (Set.mem_iUnion.2 ⟨⟨n, ⟨e, he⟩, ⟨rfl⟩⟩, hp⟩),
    fun H S p hp ↦ ?_⟩
  obtain ⟨⟨n', ⟨e, he⟩, ⟨h⟩⟩, hp⟩ := Set.mem_iUnion.1 hp
  obtain rfl : n' = n := congrArg
    (fun s : (nerve (AsSmall.{u} SimplexCategoryᵒᵖ)) _⦋0⦌ ↦ (AsSmall.down.obj s.left).unop.len) h
  exact H e he p hp

/-- If the decompositions that satisfy `P` are homotopic to each other, then one of them is enough
in `carriesToColimits_barDiagrams_iff`. -/
theorem carriesToColimits_barDiagrams_iff_of_areHomotopic {ι : Type u} {K : ι → SSet.{u}}
    {P : ∀ n, (∏ᶜ W n ⟶ strictFiber q (deltaVertex n)) → Prop}
    (hP : ∀ e e', P n e → P n e' → AreHomotopic e e') {e} (he : P n e) {Z : SSet.{u}}
    [Z.Quasicategory] {F : strictFiber q (deltaVertex n) ⟶ Z} :
    CarriesToColimits (barDiagrams K P (deltaVertex n)) F ↔
      ∀ (s : ULift.{u} (Fin (n + 2))) (x : ∀ j, (W n j) _⦋0⦌),
        PreservesColimitsIndexedBy (fun S ↦ ∃ i, S = K i) (factorInclusion x s ≫ e ≫ F) :=
  carriesToColimits_barDiagrams_iff.trans ⟨fun H ↦ H e he, fun H e' he' s x ↦
    (H s x).of_areHomotopic (((hP e e' he he').comp_right F).comp_left _)⟩

/-- Let `q` be a coCartesian fibration over `N(Δᵒᵖ)` with actions that preserve colimits separately
in each variable, such that every fiber has a decomposition. Then the universal comparison datum for
the functors that preserve colimits separately in each variable exists. -/
theorem exists_colimitComparisonDatum_of_hasBarActions [M.Quasicategory] [C.Quasicategory]
    [N.Quasicategory] [∀ n s, (W n s).Quasicategory] {ι : Type u} (K : ι → SSet.{u})
    (hq : IsCocartesianFibration q) (B : HasBarActions q (fun S ↦ ∃ i, S = K i) m c k)
    {P : ∀ n, (∏ᶜ W n ⟶ strictFiber q (deltaVertex n)) → Prop}
    (hP : ∀ n e, P n e → IsBarDecomposition m c k e) (hP' : ∀ n, ∃ e, P n e) :
    ∃ D : ColimitComparisonDatum (fun S ↦ ∃ i, S = K i) q,
      IsColimitComparisonDatum _ q (fun s _ ↦ CarriesToColimits (barDiagrams K P s)) D := by
  have : ObjectProperty.EssentiallySmall.{u} (fun S ↦ ∃ i, S = K i) :=
    .of_le (Q := .ofObj K) fun _ ⟨i, h⟩ ↦ h ▸ ObjectProperty.ofObj_apply K i
  have hsmall (s) : Small.{u} (barDiagrams K P s) := by
    refine @small_iUnion _ _ _ _ fun ⟨_, _, ⟨h⟩⟩ ↦ ?_
    subst h
    infer_instance
  refine exists_colimitComparisonDatum hq (barDiagrams K P) (fun s d hd ↦ ?_)
    fun s t g T H hT E _ F hF ↦ ?_
  · obtain ⟨⟨_, _, ⟨rfl⟩⟩, hd⟩ := Set.mem_iUnion.1 hd
    exact exists_eq_of_mem_separateColimitDiagrams hd
  · rintro S p ⟨d, hd, hp⟩
    obtain ⟨⟨n, ⟨e, he⟩, ⟨rfl⟩⟩, hd⟩ := Set.mem_iUnion.1 hd
    obtain ⟨l, rfl⟩ : ∃ l, deltaVertex l = t :=
      ⟨(AsSmall.down.obj t.left).unop.len, (ComposableArrows.ext₀ rfl)⟩
    obtain ⟨g, rfl⟩ := nerve.edgeMk_surjective g
    obtain ⟨e', he'⟩ := hP' l
    refine carriesToColimits_of_isTransport hq B (f := (AsSmall.down.map g).unop) ⟨H, hT⟩
      (hP n e he) (hP l e' he') (fun S p hp ↦ hF p ?_) p ⟨d, hd, hp⟩
    obtain ⟨d, hd, hp⟩ := hp
    exact ⟨d, Set.mem_iUnion.2 ⟨⟨l, ⟨e', he'⟩, ⟨rfl⟩⟩, hd⟩, hp⟩

end HigherAlgebra.RelativeTensor.BarUniversalProperty
