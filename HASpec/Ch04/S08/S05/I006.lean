module

public import HigherAlgebra.FinitePointed.Defs
public import HigherToposTheory.Chapter1.FullSubcategory
public import HigherToposTheory.Chapter1.GeometricKanComparison
public import HigherToposTheory.Chapter1.MappingSpaces
public import HigherToposTheory.Chapter1.SimplicialOvercategories
public import HigherToposTheory.Chapter2.CocartesianEdges
public import HigherToposTheory.Chapter3.CartesianExponentials
public import HigherToposTheory.Chapter5.FactorizationSystems
public import LeanFormalizations.Quasicategories.EdgeTransportKanCriterion
public import LeanFormalizations.Quasicategories.EquivalenceCore
public import LeanFormalizations.Quasicategories.InitialObjects
public import LeanFormalizations.Quasicategories.RightMappingSpacePostcomposition

@[expose] public section

open CategoryTheory HigherAlgebra Limits MonoidalCategory MonoidalClosed Opposite SSet
open HigherToposTheory (IsCocartesianEdge IsCocartesianFibration fullSubcategory nerveEdge
  overMappingSpace overMappingSpaceVertexEquiv simplicialJoinInl simplicialJoinInl_naturality
  simplicialOvercategory simplicialOvercategoryHomEquiv simplicialOvercategoryHomEquiv_naturality
  simplicialGeometricWeakEquivalences)
open LeanFormalizations.Quasicategories (HasSimplicialHomotopyInverse IsFinal arrowEndpoint
  rightMappingSpace rightMappingSpacePostcompose rightMappingSpaceVertexEquiv)
open scoped Simplicial

universe u

namespace HASpec

/-- Higher Algebra, Corollary 4.8.5.6 (September 2017, p. 746). Let `C⊗ → Assoc⊗` be a monoidal
∞-category and let `A, B ∈ Alg(C)` be algebra objects. The canonical transport map
`θ : Map_{Alg(C)}(A, B) → {}_A BMod_B(C) ×_{RMod_B(C)} {B}` carrying a map of algebras
`φ : A → B` to `B` regarded as an `A`-`B`-bimodule via `φ` is a homotopy equivalence.

Here `BM⊗` is the category of operators of Notation 4.3.1.5 and Definition 4.3.1.6 (with colors
`a_- = (0, 0)`, `m = (0, 1)`, `a_+ = (1, 1)`), `Assoc⊗ ↪ BM⊗` is the full subcategory on color
`a_-` (`c⁺ = 0`), `RM⊗ ↪ BM⊗` is the full subcategory on colors `{m, a_+}` (`c⁺ = 1`), and
`uBM : BM⊗ → Assoc⊗` is the forgetful map of Remark 4.3.1.8 (erasing colors to `a_-`). For
`p : C⊗ → Assoc⊗`, we form `Alg(C) = Alg_{/Assoc⊗}(C)`, `RMod(C) = Alg_{RM⊗/Assoc⊗}(C)`, and
`BMod(C) = Alg_{BM⊗/Assoc⊗}(C)` (Example 4.3.1.15).

For each `B ∈ Alg(C)`, `sBM(B) ∈ BMod(C)` is `B` regarded as a bimodule over itself (Example
4.3.1.16) and `sRM(B) ∈ RMod(C)` is `B` regarded as a right `B`-module. Since `RM⊗ ↪ BM⊗` is a
monomorphism, `restRM : BMod(C) → RMod(C)` is a categorical fibration, and its strict fiber
`F_B = BMod(C) ×_{RMod(C)} {sRM(B)}` carries the vertex `sB` lifting `sBM(B)` and the left-algebra
projection `p_B : F_B → Alg(C)` sending `sB` to `B`. To avoid any strictness assumption on the
contractible fiber `C⊗_{⟨0⟩}` (where `Assoc⊗_-` and `RM⊗` meet), the fiber of `p_B` over `A` is
taken as the homotopy fiber `E_{A, B}` via equivalences in `Alg(C)`.

The statement asserts that:
* `sB` is final in `F_B`, and `p_B` induces a categorical equivalence `(F_B)_{/sB} ⟶ Alg(C)_{/B}`;
* for every `A ∈ Alg(C)`, the canonical transport span
  `Map_{Alg(C)}(A, B) → Q_{A, B} ← P_{A, B} → E_{A, B}`
  between `Map_{Alg(C)}(A, B) = fiber (Alg(C)_{/B} → Alg(C)) A` and the homotopy fiber `E_{A, B}`
  of `F_B → Alg(C)` over `A` consists of geometric weak homotopy equivalences. -/
def algebraMapToBimoduleEquivalence : Prop :=
  let inert {M N : FinitePointed.{u}} (f : M ⟶ N) : Prop :=
    ∀ i : ULift.{u} (Fin N.arity), ∃! x : Option (ULift.{u} (Fin M.arity)), f.toFun x = some i
  let ρ (N : FinitePointed.{u}) (i : ULift.{u} (Fin N.arity)) : N ⟶ FinitePointed.obj 1 :=
    ⟨fun x ↦ if x = some i then some ⟨0⟩ else none, by simp⟩
  let isFiberwiseOrder {M N : FinitePointed.{u}} (α : M ⟶ N)
      (le : ULift.{u} (Fin M.arity) → ULift.{u} (Fin M.arity) → Prop) : Prop :=
    (∀ a b, le a b → ∃ j, α.toFun (some a) = some j ∧ α.toFun (some b) = some j) ∧
    (∀ a j, α.toFun (some a) = some j → le a a) ∧
    (∀ a b c, le a b → le b c → le a c) ∧
    (∀ a b, le a b → le b a → a = b) ∧
    ∀ a b j, α.toFun (some a) = some j → α.toFun (some b) = some j → le a b ∨ le b a
  let BMObj : Type u :=
    Σ N : FinitePointed.{u},
      { c : (ULift.{u} (Fin N.arity) → Fin 2) × (ULift.{u} (Fin N.arity) → Fin 2) //
        ∀ i, c.1 i ≤ c.2 i }
  let isBMColors {A B : BMObj} (α : A.1 ⟶ B.1)
      (le : ULift.{u} (Fin A.1.arity) → ULift.{u} (Fin A.1.arity) → Prop) : Prop :=
    ∀ j : ULift.{u} (Fin B.1.arity),
      (B.2.1.1 j = 0 ∧ B.2.1.2 j = 0 →
        ∀ i, α.toFun (some i) = some j → A.2.1.1 i = 0 ∧ A.2.1.2 i = 0) ∧
      (B.2.1.1 j = 1 ∧ B.2.1.2 j = 1 →
        ∀ i, α.toFun (some i) = some j → A.2.1.1 i = 1 ∧ A.2.1.2 i = 1) ∧
      (B.2.1.1 j = 0 ∧ B.2.1.2 j = 1 →
        (∃! i₀, α.toFun (some i₀) = some j ∧ A.2.1.1 i₀ = 0 ∧ A.2.1.2 i₀ = 1) ∧
        ∀ i₀, α.toFun (some i₀) = some j → A.2.1.1 i₀ = 0 → A.2.1.2 i₀ = 1 →
          ∀ i, α.toFun (some i) = some j → i ≠ i₀ →
            (le i i₀ → A.2.1.1 i = 0 ∧ A.2.1.2 i = 0) ∧
            (le i₀ i → A.2.1.1 i = 1 ∧ A.2.1.2 i = 1))
  let BMHom (A B : BMObj) : Type u :=
    { f : (A.1 ⟶ B.1) × (ULift.{u} (Fin A.1.arity) → ULift.{u} (Fin A.1.arity) → Prop) //
      isFiberwiseOrder f.1 f.2 ∧ isBMColors f.1 f.2 }
  letI : SmallCategory BMObj :=
    { Hom := BMHom
      id := fun A ↦ ⟨(𝟙 A.1, fun a b ↦ a = b),
        ⟨⟨fun a _ h ↦ ⟨a, rfl, h ▸ rfl⟩, fun _ _ _ ↦ rfl, fun _ _ _ h h' ↦ h.trans h',
          fun _ _ h _ ↦ h, fun _ _ _ ha hb ↦ .inl (Option.some.inj (ha.trans hb.symm))⟩,
         fun j ↦
          ⟨fun h i hi ↦ (Option.some.inj hi).symm ▸ h,
           fun h i hi ↦ (Option.some.inj hi).symm ▸ h,
           fun h ↦ ⟨⟨j, ⟨rfl, h⟩, fun i hi ↦ Option.some.inj hi.1⟩,
             fun i₀ hi₀ _ _ i hi hne ↦ by
               have e1 : i₀ = j := Option.some.inj hi₀
               have e2 : i = j := Option.some.inj hi
               exact absurd (e2.trans e1.symm) hne⟩⟩⟩⟩
      comp := fun {A B C} f g ↦
        ⟨(f.1.1 ≫ g.1.1, fun a b ↦ ∃ j₁ j₂, f.1.1.toFun (some a) = some j₁ ∧
          f.1.1.toFun (some b) = some j₂ ∧ g.1.2 j₁ j₂ ∧ (j₁ = j₂ → f.1.2 a b)), by
          refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, fun k ↦ ⟨?_, ?_, ?_⟩⟩
          · rintro a b ⟨j₁, j₂, ha, hb, hgj, _⟩
            obtain ⟨k, hk₁, hk₂⟩ := g.2.1.1 j₁ j₂ hgj
            exact ⟨k, by change g.1.1.toFun (f.1.1.toFun (some a)) = some k; rw [ha]; exact hk₁,
              by change g.1.1.toFun (f.1.1.toFun (some b)) = some k; rw [hb]; exact hk₂⟩
          · intro a k ha
            change g.1.1.toFun (f.1.1.toFun (some a)) = some k at ha
            cases hf : f.1.1.toFun (some a) with
            | none => rw [hf, g.1.1.map_point] at ha; cases ha
            | some j =>
              rw [hf] at ha
              exact ⟨j, j, hf, hf, g.2.1.2.1 j k ha, fun _ ↦ f.2.1.2.1 a j hf⟩
          · rintro a b c ⟨j₁, j₂, ha, hb, hg₁, hf₁⟩ ⟨j₂', j₃, hb', hc, hg₂, hf₂⟩
            have hj : j₂' = j₂ := Option.some.inj (hb'.symm.trans hb)
            subst hj
            refine ⟨j₁, j₃, ha, hc, g.2.1.2.2.1 j₁ j₂' j₃ hg₁ hg₂, fun h13 ↦ ?_⟩
            subst h13
            have h12 : j₁ = j₂' := g.2.1.2.2.2.1 j₁ j₂' hg₁ hg₂
            subst h12
            exact f.2.1.2.2.1 a b c (hf₁ rfl) (hf₂ rfl)
          · rintro a b ⟨j₁, j₂, ha, hb, hg₁, hf₁⟩ ⟨j₂', j₁', hb', ha', hg₂, hf₂⟩
            have h1 : j₁' = j₁ := Option.some.inj (ha'.symm.trans ha)
            have h2 : j₂' = j₂ := Option.some.inj (hb'.symm.trans hb)
            subst h1; subst h2
            have hj : j₁' = j₂' := g.2.1.2.2.2.1 j₁' j₂' hg₁ hg₂
            subst hj
            exact f.2.1.2.2.2.1 a b (hf₁ rfl) (hf₂ rfl)
          · intro a b k ha hb
            change g.1.1.toFun (f.1.1.toFun (some a)) = some k at ha
            change g.1.1.toFun (f.1.1.toFun (some b)) = some k at hb
            cases hfa : f.1.1.toFun (some a) with
            | none => rw [hfa, g.1.1.map_point] at ha; cases ha
            | some j₁ =>
              cases hfb : f.1.1.toFun (some b) with
              | none => rw [hfb, g.1.1.map_point] at hb; cases hb
              | some j₂ =>
                rw [hfa] at ha; rw [hfb] at hb
                by_cases h12 : j₁ = j₂
                · subst h12
                  rcases f.2.1.2.2.2.2 a b j₁ hfa hfb with hab | hba
                  · exact .inl ⟨j₁, j₁, hfa, hfb, g.2.1.2.1 j₁ k ha, fun _ ↦ hab⟩
                  · exact .inr ⟨j₁, j₁, hfb, hfa, g.2.1.2.1 j₁ k hb, fun _ ↦ hba⟩
                · rcases g.2.1.2.2.2.2 j₁ j₂ k ha hb with hg12 | hg21
                  · exact .inl ⟨j₁, j₂, hfa, hfb, hg12, fun h ↦ absurd h h12⟩
                  · exact .inr ⟨j₂, j₁, hfb, hfa, hg21, fun h ↦ absurd h.symm h12⟩
          · intro hk i hi
            change g.1.1.toFun (f.1.1.toFun (some i)) = some k at hi
            cases hf : f.1.1.toFun (some i) with
            | none => rw [hf, g.1.1.map_point] at hi; cases hi
            | some j => rw [hf] at hi; exact (f.2.2 j).1 ((g.2.2 k).1 hk j hi) i hf
          · intro hk i hi
            change g.1.1.toFun (f.1.1.toFun (some i)) = some k at hi
            cases hf : f.1.1.toFun (some i) with
            | none => rw [hf, g.1.1.map_point] at hi; cases hi
            | some j => rw [hf] at hi; exact (f.2.2 j).2.1 ((g.2.2 k).2.1 hk j hi) i hf
          · intro hk
            obtain ⟨⟨j₀, ⟨hj₀g, hj₀c1, hj₀c2⟩, hj₀u⟩, hj₀ord⟩ := (g.2.2 k).2.2 hk
            obtain ⟨⟨i₀, ⟨hi₀f, hi₀c1, hi₀c2⟩, hi₀u⟩, hi₀ord⟩ := (f.2.2 j₀).2.2 ⟨hj₀c1, hj₀c2⟩
            have hi₀fg : (f.1.1 ≫ g.1.1).toFun (some i₀) = some k := by
              change g.1.1.toFun (f.1.1.toFun (some i₀)) = some k
              rw [hi₀f]; exact hj₀g
            refine ⟨⟨i₀, ⟨hi₀fg, hi₀c1, hi₀c2⟩, fun i ⟨hifg, hic1, hic2⟩ ↦ ?_⟩,
              fun i₀' hi₀' hc1 hc2 i hi hne ↦ ?_⟩
            · change g.1.1.toFun (f.1.1.toFun (some i)) = some k at hifg
              cases hfi : f.1.1.toFun (some i) with
              | none => rw [hfi, g.1.1.map_point] at hifg; cases hifg
              | some j =>
                rw [hfi] at hifg
                have hj : j = j₀ := by
                  by_contra hne
                  rcases g.2.1.2.2.2.2 j j₀ k hifg hj₀g with hjj₀ | hj₀j
                  · have h0' := (f.2.2 j).1 ((hj₀ord j₀ hj₀g hj₀c1 hj₀c2 j hifg hne).1 hjj₀) i hfi
                    rw [h0'.2] at hic2; cases hic2
                  · have h1' := (f.2.2 j).2.1 ((hj₀ord j₀ hj₀g hj₀c1 hj₀c2 j hifg hne).2 hj₀j) i hfi
                    rw [h1'.1] at hic1; cases hic1
                subst hj; exact hi₀u i ⟨hfi, hic1, hic2⟩
            · have hi₀eq : i₀' = i₀ := by
                change g.1.1.toFun (f.1.1.toFun (some i₀')) = some k at hi₀'
                cases hfi' : f.1.1.toFun (some i₀') with
                | none => rw [hfi', g.1.1.map_point] at hi₀'; cases hi₀'
                | some j =>
                  rw [hfi'] at hi₀'
                  have hj : j = j₀ := by
                    by_contra hne'
                    rcases g.2.1.2.2.2.2 j j₀ k hi₀' hj₀g with hjj₀ | hj₀j
                    · have h0' := (f.2.2 j).1 ((hj₀ord j₀ hj₀g hj₀c1 hj₀c2 j hi₀' hne').1 hjj₀) i₀' hfi'
                      rw [h0'.2] at hc2; cases hc2
                    · have h1' := (f.2.2 j).2.1 ((hj₀ord j₀ hj₀g hj₀c1 hj₀c2 j hi₀' hne').2 hj₀j) i₀' hfi'
                      rw [h1'.1] at hc1; cases hc1
                  subst hj; exact hi₀u i₀' ⟨hfi', hc1, hc2⟩
              subst i₀'
              change g.1.1.toFun (f.1.1.toFun (some i)) = some k at hi
              cases hfi : f.1.1.toFun (some i) with
              | none => rw [hfi, g.1.1.map_point] at hi; cases hi
              | some j =>
                rw [hfi] at hi
                refine ⟨?_, ?_⟩
                · rintro ⟨j₁, j₂, hfa, hfb, hgj, hfj⟩
                  have e1 : j₁ = j := Option.some.inj (hfa.symm.trans hfi)
                  have e2 : j₂ = j₀ := Option.some.inj (hfb.symm.trans hi₀f)
                  subst e1; subst e2
                  by_cases hjj₀ : j₁ = j₂
                  · subst hjj₀
                    exact (hi₀ord i₀ hi₀f hi₀c1 hi₀c2 i hfi hne).1 (hfj rfl)
                  · exact (f.2.2 j₁).1 ((hj₀ord j₂ hj₀g hj₀c1 hj₀c2 j₁ hi hjj₀).1 hgj) i hfi
                · rintro ⟨j₁, j₂, hfa, hfb, hgj, hfj⟩
                  have e1 : j₁ = j₀ := Option.some.inj (hfa.symm.trans hi₀f)
                  have e2 : j₂ = j := Option.some.inj (hfb.symm.trans hfi)
                  subst e1; subst e2
                  by_cases hjj₀ : j₂ = j₁
                  · subst hjj₀
                    exact (hi₀ord i₀ hi₀f hi₀c1 hi₀c2 i hfi hne).2 (hfj rfl)
                  · exact (f.2.2 j₂).2.1 ((hj₀ord j₁ hj₀g hj₀c1 hj₀c2 j₂ hi hjj₀).2 hgj) i hfi⟩
      id_comp := fun f ↦ Subtype.ext <| Prod.ext (Category.id_comp f.1.1) <|
        funext fun a ↦ funext fun b ↦ propext ⟨by
          rintro ⟨j₁, j₂, ha, hb, hgj, _⟩
          have h1 : j₁ = a := Option.some.inj ha.symm
          have h2 : j₂ = b := Option.some.inj hb.symm
          subst h1; subst h2; exact hgj,
          fun h ↦ ⟨a, b, rfl, rfl, h, fun h' ↦ h'⟩⟩
      comp_id := fun f ↦ Subtype.ext <| Prod.ext (Category.comp_id f.1.1) <|
        funext fun a ↦ funext fun b ↦ propext ⟨by
          rintro ⟨j₁, j₂, _, _, hj, hf⟩; exact hf hj,
          fun h ↦ let ⟨j, ha, hb⟩ := f.2.1.1 a b h; ⟨j, j, ha, hb, rfl, fun _ ↦ h⟩⟩
      assoc := fun f g h ↦ Subtype.ext <| Prod.ext (Category.assoc f.1.1 g.1.1 h.1.1) <|
        funext fun a ↦ funext fun b ↦ propext ⟨by
          rintro ⟨k₁, k₂, ha, hb, hhk, hfg⟩
          change g.1.1.toFun (f.1.1.toFun (some a)) = some k₁ at ha
          change g.1.1.toFun (f.1.1.toFun (some b)) = some k₂ at hb
          cases hfa : f.1.1.toFun (some a) with
          | none => rw [hfa, g.1.1.map_point] at ha; cases ha
          | some j₁ =>
            cases hfb : f.1.1.toFun (some b) with
            | none => rw [hfb, g.1.1.map_point] at hb; cases hb
            | some j₂ =>
              rw [hfa] at ha; rw [hfb] at hb
              refine ⟨j₁, j₂, hfa, hfb, ⟨k₁, k₂, ha, hb, hhk, fun hk ↦ ?_⟩, fun hj ↦ ?_⟩
              · obtain ⟨j₁', j₂', hfa', hfb', hg, _⟩ := hfg hk
                have e1 : j₁' = j₁ := Option.some.inj (hfa'.symm.trans hfa)
                have e2 : j₂' = j₂ := Option.some.inj (hfb'.symm.trans hfb)
                subst e1; subst e2; exact hg
              · subst hj
                have hk : k₁ = k₂ := Option.some.inj (ha.symm.trans hb)
                obtain ⟨j₁', j₂', hfa', hfb', _, hf'⟩ := hfg hk
                have e1 : j₁' = j₁ := Option.some.inj (hfa'.symm.trans hfa)
                have e2 : j₂' = j₁ := Option.some.inj (hfb'.symm.trans hfb)
                subst e1; subst e2; exact hf' rfl, by
          rintro ⟨j₁, j₂, hfa, hfb, ⟨k₁, k₂, hga, hgb, hhk, hgj⟩, hfj⟩
          refine ⟨k₁, k₂,
            by change g.1.1.toFun (f.1.1.toFun (some a)) = some k₁; rw [hfa]; exact hga,
            by change g.1.1.toFun (f.1.1.toFun (some b)) = some k₂; rw [hfb]; exact hgb,
            hhk, fun hk ↦ ⟨j₁, j₂, hfa, hfb, hgj hk, hfj⟩⟩⟩ }
  let BMNerve : SSet.{u} := nerve BMObj
  let bmForget : BMObj ⥤ FinitePointed.{u} := { obj := fun A ↦ A.1, map := fun f ↦ f.1.1 }
  let bmMap : BMNerve ⟶ FinitePointed.nerve.{u} := nerveMap bmForget
  let AssocNerve : BMNerve.Subcomplex :=
    fullSubcategory BMNerve fun X ↦ ∀ i, ((HomotopyCategory.objEquiv X).obj 0).2.1.2 i = 0
  let RMNerve : BMNerve.Subcomplex :=
    fullSubcategory BMNerve fun X ↦ ∀ i, ((HomotopyCategory.objEquiv X).obj 0).2.1.2 i = 1
  let assocMap : (AssocNerve : SSet.{u}) ⟶ FinitePointed.nerve.{u} := AssocNerve.ι ≫ bmMap
  let eraseColors : BMObj ⥤ BMObj :=
    { obj := fun A ↦ ⟨A.1, ⟨(fun _ ↦ 0, fun _ ↦ 0), fun _ ↦ le_rfl⟩⟩
      map := fun f ↦ ⟨f.1, ⟨f.2.1, fun _ ↦ ⟨fun _ _ _ ↦ ⟨rfl, rfl⟩,
        ⟨(fun h _ _ ↦ by cases h.1), (fun h ↦ by cases h.2)⟩⟩⟩⟩ }
  let uBM : BMNerve ⟶ (AssocNerve : SSet.{u}) :=
    SSet.Subcomplex.lift (nerveMap eraseColors) (by
      rintro n _ ⟨y, rfl⟩ v i
      rfl)
  let uRM : (RMNerve : SSet.{u}) ⟶ (AssocNerve : SSet.{u}) := RMNerve.ι ≫ uBM
  let isInfinityOperad (X : SSet.{u}) [X.Quasicategory] (p : X ⟶ FinitePointed.nerve.{u}) : Prop :=
    let over (x : X _⦋0⦌) (M : FinitePointed.{u}) : Prop :=
      p.app (op ⦋0⦌) x = ComposableArrows.mk₀ M
    let edgeOver {x y : X _⦋0⦌} (e : Edge x y) {M N : FinitePointed.{u}} (f : M ⟶ N) : Prop :=
      p.app (op ⦋1⦌) e.edge = ComposableArrows.mk₁ f
    let cocartesian {x y : X _⦋0⦌} (e : Edge x y) : Prop :=
      IsCocartesianEdge p (SSet.yonedaEquiv.symm e.edge)
    let mapOver (x y : X _⦋0⦌) {M N : FinitePointed.{u}} (f : M ⟶ N) :
        (rightMappingSpace x y).Subcomplex :=
      { obj n := {s | ∀ v : ⦋0⦌ ⟶ n.unop,
          edgeOver (rightMappingSpaceVertexEquiv x y ((rightMappingSpace x y).map v.op s)) f}
        map g s hs v := by simpa using hs (v ≫ g.unop) }
    let comparison {M N : FinitePointed.{u}} (f : M ⟶ N) (x y : X _⦋0⦌)
        (z : ULift.{u} (Fin N.arity) → X _⦋0⦌) (e : ∀ i, Edge y (z i)) : Prop :=
      ∃ φ : (mapOver x y f : SSet.{u}) ⟶ ∏ᶜ fun i ↦ (mapOver x (z i) (f ≫ ρ N i) : SSet.{u}),
        (∀ i, φ ≫ Pi.π _ i ≫ (mapOver x (z i) (f ≫ ρ N i)).ι =
          (mapOver x y f).ι ≫ rightMappingSpacePostcompose x (e i)) ∧
        HasSimplicialHomotopyInverse φ
    let one : Prop := ∀ (M N : FinitePointed.{u}) (f : M ⟶ N), inert f →
      ∀ x, over x M → ∃ (y : X _⦋0⦌) (e : Edge x y), edgeOver e f ∧ cocartesian e
    let two : Prop := ∀ (M N : FinitePointed.{u}) (f : M ⟶ N) (x y : X _⦋0⦌),
      over x M → over y N → ∀ (z : ULift.{u} (Fin N.arity) → X _⦋0⦌) (e : ∀ i, Edge y (z i)),
        (∀ i, edgeOver (e i) (ρ N i) ∧ cocartesian (e i)) → comparison f x y z e
    let three : Prop := ∀ (N : FinitePointed.{u}) (z : ULift.{u} (Fin N.arity) → X _⦋0⦌),
      (∀ i, over (z i) (FinitePointed.obj 1)) → ∃ (y : X _⦋0⦌) (e : ∀ i, Edge y (z i)),
        over y N ∧ ∀ i, edgeOver (e i) (ρ N i) ∧ cocartesian (e i)
    one ∧ two ∧ three
  let inertEdge {X : SSet.{u}} (p : X ⟶ FinitePointed.nerve.{u})
      (e : (Δ[1] : SSet.{u}) ⟶ X) : Prop :=
    (∃ (M N : FinitePointed.{u}) (f : M ⟶ N), e ≫ p = nerveEdge f ∧ inert f) ∧
      IsCocartesianEdge p e
  let isOperadMap {X Y : SSet.{u}} (p : X ⟶ FinitePointed.nerve.{u})
      (q : Y ⟶ FinitePointed.nerve.{u}) (F : X ⟶ Y) : Prop :=
    F ≫ q = p ∧ ∀ e : (Δ[1] : SSet.{u}) ⟶ X, inertEdge p e → inertEdge q (e ≫ F)
  let isOperadCocartesianFibration {X O : SSet.{u}} [X.Quasicategory]
      (r : O ⟶ FinitePointed.nerve.{u}) (p : X ⟶ O) : Prop :=
    IsCocartesianFibration p ∧ isInfinityOperad X (p ≫ r)
  let Fun {P X S : SSet.{u}} (a : P ⟶ S) (p : X ⟶ S) : SSet.{u} :=
    overMappingSpace (Over.mk a) (Over.mk p)
  let map {P X S : SSet.{u}} {a : P ⟶ S} {p : X ⟶ S} (F : (Fun a p) _⦋0⦌) : P ⟶ X :=
    (overMappingSpaceVertexEquiv (Over.mk a) (Over.mk p) F).left
  let AlgOver {P X O : SSet.{u}} (r : O ⟶ FinitePointed.nerve.{u}) (α : P ⟶ O) (p : X ⟶ O) :
      (Fun α p).Subcomplex :=
    fullSubcategory (Fun α p) fun F ↦
      isOperadMap (α ≫ r) (p ≫ r) (map (HomotopyCategory.objEquiv F))
  let iOver {P X O : SSet.{u}} (r : O ⟶ FinitePointed.nerve.{u}) (α : P ⟶ O) (p : X ⟶ O) :
      (AlgOver r α p : SSet.{u}) ⟶ (ihom P).obj X :=
    (AlgOver r α p).ι ≫ pullback.fst _ _
  let fiber {X S : SSet.{u}} (p : X ⟶ S) (T : S _⦋0⦌) : SSet.{u} :=
    pullback p (SSet.const T : (Δ[0] : SSet.{u}) ⟶ S)
  let inc {X S : SSet.{u}} (p : X ⟶ S) (T : S _⦋0⦌) : fiber p T ⟶ X := pullback.fst _ _
  let overForget {X : SSet.{u}} (x : X _⦋0⦌) :
      simplicialOvercategory (SSet.const x : (Δ[0] : SSet.{u}) ⟶ X) ⟶ X :=
    simplicialJoinInl _ _ ≫
      (simplicialOvercategoryHomEquiv (SSet.const x : (Δ[0] : SSet.{u}) ⟶ X) _ (𝟙 _)).val
  let overPostcomp {X Y : SSet.{u}} (f : X ⟶ Y) (x : X _⦋0⦌) (y : Y _⦋0⦌)
      (hxy : f.app (op ⦋0⦌) x = y) :
      simplicialOvercategory (SSet.const x : (Δ[0] : SSet.{u}) ⟶ X) ⟶
        simplicialOvercategory (SSet.const y : (Δ[0] : SSet.{u}) ⟶ Y) :=
    (simplicialOvercategoryHomEquiv (SSet.const y : (Δ[0] : SSet.{u}) ⟶ Y) _).symm
      ⟨(simplicialOvercategoryHomEquiv (SSet.const x : (Δ[0] : SSet.{u}) ⟶ X) _ (𝟙 _)).val ≫ f, by
        rw [← Category.assoc,
          (simplicialOvercategoryHomEquiv (SSet.const x : (Δ[0] : SSet.{u}) ⟶ X) _ (𝟙 _)).property,
          SSet.const_comp, hxy]⟩
  ∀ (Cten : SSet.{u}) [Cten.Quasicategory] (p : Cten ⟶ (AssocNerve : SSet.{u})),
    isOperadCocartesianFibration assocMap p →
    let AlgC := AlgOver assocMap (𝟙 (AssocNerve : SSet.{u})) p
    let RModC := AlgOver assocMap uRM p
    let BModC := AlgOver assocMap uBM p
    (∃ (sBM : (AlgC : SSet.{u}) ⟶ (BModC : SSet.{u}))
        (sRM : (AlgC : SSet.{u}) ⟶ (RModC : SSet.{u}))
        (restL : (BModC : SSet.{u}) ⟶ (AlgC : SSet.{u}))
        (restRM : (BModC : SSet.{u}) ⟶ (RModC : SSet.{u})),
      sBM ≫ iOver assocMap uBM p =
        iOver assocMap (𝟙 (AssocNerve : SSet.{u})) p ≫ (pre uBM).app Cten ∧
      sRM ≫ iOver assocMap uRM p =
        iOver assocMap (𝟙 (AssocNerve : SSet.{u})) p ≫ (pre uRM).app Cten ∧
      restL ≫ iOver assocMap (𝟙 (AssocNerve : SSet.{u})) p =
        iOver assocMap uBM p ≫ (pre AssocNerve.ι).app Cten ∧
      restRM ≫ iOver assocMap uRM p =
        iOver assocMap uBM p ≫ (pre RMNerve.ι).app Cten) ∧
    ∀ (sBM : (AlgC : SSet.{u}) ⟶ (BModC : SSet.{u}))
      (sRM : (AlgC : SSet.{u}) ⟶ (RModC : SSet.{u}))
      (restL : (BModC : SSet.{u}) ⟶ (AlgC : SSet.{u}))
      (restRM : (BModC : SSet.{u}) ⟶ (RModC : SSet.{u})),
      sBM ≫ iOver assocMap uBM p =
        iOver assocMap (𝟙 (AssocNerve : SSet.{u})) p ≫ (pre uBM).app Cten →
      sRM ≫ iOver assocMap uRM p =
        iOver assocMap (𝟙 (AssocNerve : SSet.{u})) p ≫ (pre uRM).app Cten →
      restL ≫ iOver assocMap (𝟙 (AssocNerve : SSet.{u})) p =
        iOver assocMap uBM p ≫ (pre AssocNerve.ι).app Cten →
      restRM ≫ iOver assocMap uRM p =
        iOver assocMap uBM p ≫ (pre RMNerve.ι).app Cten →
      ∀ B : (AlgC : SSet.{u}) _⦋0⦌,
        let FB : SSet.{u} := fiber restRM (sRM.app (op ⦋0⦌) B)
        let pB : FB ⟶ (AlgC : SSet.{u}) := inc restRM (sRM.app (op ⦋0⦌) B) ≫ restL
        (∃ sB : FB _⦋0⦌,
          (inc restRM (sRM.app (op ⦋0⦌) B)).app (op ⦋0⦌) sB = sBM.app (op ⦋0⦌) B) ∧
        ∀ sB : FB _⦋0⦌,
          (inc restRM (sRM.app (op ⦋0⦌) B)).app (op ⦋0⦌) sB = sBM.app (op ⦋0⦌) B →
          ∀ hsB : pB.app (op ⦋0⦌) sB = B,
            let pBOver : simplicialOvercategory (SSet.const sB : (Δ[0] : SSet.{u}) ⟶ FB) ⟶
                simplicialOvercategory (SSet.const B : (Δ[0] : SSet.{u}) ⟶ (AlgC : SSet.{u})) :=
              overPostcomp pB sB B hsB
            IsFinal FB sB ∧
            SSet.categoricalEquivalences pBOver ∧
            ∀ A : (AlgC : SSet.{u}) _⦋0⦌,
              let K := SSet.equivalenceCore (AlgC : SSet.{u})
              ∀ A₀ : (K : SSet.{u}) _⦋0⦌, K.ι.app (op ⦋0⦌) A₀ = A →
              let PathA : SSet.{u} :=
                pullback (arrowEndpoint (K : SSet.{u}) 0 ≫ K.ι)
                  (SSet.const A : (Δ[0] : SSet.{u}) ⟶ (AlgC : SSet.{u}))
              let targetA : PathA ⟶ (AlgC : SSet.{u}) :=
                pullback.fst (arrowEndpoint (K : SSet.{u}) 0 ≫ K.ι)
                  (SSet.const A : (Δ[0] : SSet.{u}) ⟶ (AlgC : SSet.{u})) ≫
                  arrowEndpoint (K : SSet.{u}) 1 ≫ K.ι
              let EAB : SSet.{u} := pullback pB targetA
              let PAB : SSet.{u} := pullback (overForget sB ≫ pB) targetA
              let QAB : SSet.{u} := pullback (overForget B) targetA
              let MapAB : SSet.{u} := fiber (overForget B) A
              let π₁ : PAB ⟶ QAB :=
                pullback.map (overForget sB ≫ pB) targetA (overForget B) targetA
                  pBOver (𝟙 PathA) (𝟙 (AlgC : SSet.{u}))
                  (by
                    have hnat := simplicialOvercategoryHomEquiv_naturality
                      (SSet.const B : (Δ[0] : SSet.{u}) ⟶ (AlgC : SSet.{u})) pBOver (𝟙 _)
                    rw [Category.comp_id] at hnat
                    have hval : (simplicialOvercategoryHomEquiv
                        (SSet.const B : (Δ[0] : SSet.{u}) ⟶ (AlgC : SSet.{u})) _ pBOver).val =
                        (simplicialOvercategoryHomEquiv
                          (SSet.const sB : (Δ[0] : SSet.{u}) ⟶ FB) _ (𝟙 _)).val ≫ pB :=
                      congrArg Subtype.val ((simplicialOvercategoryHomEquiv
                        (SSet.const B : (Δ[0] : SSet.{u}) ⟶ (AlgC : SSet.{u})) _).apply_symm_apply _)
                    have hcomm : pBOver ≫ overForget B = overForget sB ≫ pB := by
                      calc pBOver ≫ overForget B
                          = (pBOver ≫ simplicialJoinInl _ _) ≫
                              (simplicialOvercategoryHomEquiv _ _ (𝟙 _)).val :=
                            (Category.assoc _ _ _).symm
                        _ = simplicialJoinInl _ _ ≫
                              (simplicialOvercategoryHomEquiv _ _ pBOver).val := by
                            rw [← simplicialJoinInl_naturality pBOver (𝟙 _), Category.assoc, hnat]
                        _ = overForget sB ≫ pB := by
                            rw [hval, ← Category.assoc]
                    exact (Category.comp_id (overForget sB ≫ pB)).trans hcomm.symm)
                  ((Category.comp_id targetA).trans (Category.id_comp targetA).symm)
              let π₂ : PAB ⟶ EAB :=
                pullback.map (overForget sB ≫ pB) targetA pB targetA
                  (overForget sB) (𝟙 PathA) (𝟙 (AlgC : SSet.{u}))
                  (Category.comp_id (overForget sB ≫ pB))
                  ((Category.comp_id targetA).trans (Category.id_comp targetA).symm)
              let constLoop : (Δ[0] : SSet.{u}) ⟶ (ihom (Δ[1] : SSet.{u})).obj (K : SSet.{u}) :=
                MonoidalClosed.curry (CartesianMonoidalCategory.fst (Δ[1] : SSet.{u}) (Δ[0] : SSet.{u}) ≫
                  (SSet.const A₀ : (Δ[1] : SSet.{u}) ⟶ (K : SSet.{u})))
              ∀ h0 : constLoop ≫ arrowEndpoint (K : SSet.{u}) 0 ≫ K.ι =
                  (SSet.const A : (Δ[0] : SSet.{u}) ⟶ (AlgC : SSet.{u})),
                ∀ h1 : constLoop ≫ arrowEndpoint (K : SSet.{u}) 1 ≫ K.ι =
                    (SSet.const A : (Δ[0] : SSet.{u}) ⟶ (AlgC : SSet.{u})),
                  let idPathA : (Δ[0] : SSet.{u}) ⟶ PathA :=
                    pullback.lift constLoop (𝟙 (Δ[0] : SSet.{u}))
                      (h0.trans (Category.id_comp (SSet.const A : (Δ[0] : SSet.{u}) ⟶ (AlgC : SSet.{u}))).symm)
                  let mapToQ : MapAB ⟶ QAB :=
                    pullback.lift
                      (pullback.fst (overForget B) (SSet.const A : (Δ[0] : SSet.{u}) ⟶ (AlgC : SSet.{u})))
                      (pullback.snd (overForget B) (SSet.const A : (Δ[0] : SSet.{u}) ⟶ (AlgC : SSet.{u})) ≫ idPathA)
                      (by
                        have ht : idPathA ≫ targetA =
                            (SSet.const A : (Δ[0] : SSet.{u}) ⟶ (AlgC : SSet.{u})) := by
                          dsimp only [idPathA, targetA]
                          rw [← Category.assoc, pullback.lift_fst]
                          exact h1
                        rw [Category.assoc, ht]
                        exact pullback.condition)
                  simplicialGeometricWeakEquivalences mapToQ ∧
                  simplicialGeometricWeakEquivalences π₁ ∧
                  simplicialGeometricWeakEquivalences π₂

end HASpec
