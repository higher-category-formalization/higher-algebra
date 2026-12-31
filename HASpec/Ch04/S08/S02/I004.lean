module

public import HigherAlgebra.FinitePointed.Defs
public import HigherToposTheory.Chapter2.CocartesianEdges
public import HigherToposTheory.Chapter2.HomotopicMorphisms
public import HigherToposTheory.Chapter5.FactorizationSystems
public import HigherToposTheory.Chapter5.LocalizationUnitCriterion
public import LeanFormalizations.Quasicategories.EdgeTransportKanCriterion
public import LeanFormalizations.Quasicategories.RightMappingSpacePostcomposition

@[expose] public section

open CategoryTheory HigherAlgebra Limits MonoidalCategory Opposite SSet
open CartesianMonoidalCategory (fst lift snd)
open HigherToposTheory (AreHomotopic IsCocartesianEdge IsCocartesianFibration IsEquivalenceEdge
  LocalizationUnit nerveEdge)
open LeanFormalizations.Quasicategories (HasSimplicialHomotopyInverse rightMappingSpace
  rightMappingSpacePostcompose rightMappingSpaceVertexEquiv)
open scoped Simplicial

universe u

namespace HASpec

namespace IdempotentObjectLocalization

def AssocObj : Type u := PUnit.{u + 1} × FinitePointed.{u}

def AssocHom (M N : AssocObj.{u}) : Type u :=
  { p : Σ f : M.2 ⟶ N.2, ∀ j : ULift.{u} (Fin N.2.arity),
      { i : ULift.{u} (Fin M.2.arity) // f.toFun (some i) = some j } →
      { i : ULift.{u} (Fin M.2.arity) // f.toFun (some i) = some j } → Prop //
    ∀ j, (∀ a, p.2 j a a) ∧ (∀ a b c, p.2 j a b → p.2 j b c → p.2 j a c) ∧
      (∀ a b, p.2 j a b → p.2 j b a → a = b) ∧ (∀ a b, p.2 j a b ∨ p.2 j b a) }

private theorem assocRelCongr {M N : AssocObj.{u}} (h : AssocHom M N)
    {j₁ j₂ : ULift.{u} (Fin N.2.arity)} (hj : j₁ = j₂)
    {a₁ : { i : ULift.{u} (Fin M.2.arity) // h.1.1.toFun (some i) = some j₁ }}
    {b₁ : { i : ULift.{u} (Fin M.2.arity) // h.1.1.toFun (some i) = some j₁ }}
    {a₂ : { i : ULift.{u} (Fin M.2.arity) // h.1.1.toFun (some i) = some j₂ }}
    {b₂ : { i : ULift.{u} (Fin M.2.arity) // h.1.1.toFun (some i) = some j₂ }}
    (ha : a₁.1 = a₂.1) (hb : b₁.1 = b₂.1) :
    h.1.2 j₁ a₁ b₁ → h.1.2 j₂ a₂ b₂ := by
  subst hj
  have ha' : a₁ = a₂ := Subtype.ext ha
  have hb' : b₁ = b₂ := Subtype.ext hb
  subst ha'; subst hb'; exact id

def assocLiftMid {L M N : AssocObj.{u}} (h₁ : AssocHom L M) (h₂ : AssocHom M N)
    {k : ULift.{u} (Fin N.2.arity)}
    (a : { i : ULift.{u} (Fin L.2.arity) // (h₁.1.1 ≫ h₂.1.1).toFun (some i) = some k }) :
    { b : ULift.{u} (Fin M.2.arity) //
      h₁.1.1.toFun (some a.1) = some b ∧ h₂.1.1.toFun (some b) = some k } := by
  have h := a.2
  change h₂.1.1.toFun (h₁.1.1.toFun (some a.1)) = some k at h
  cases hm : h₁.1.1.toFun (some a.1) with
  | none =>
    rw [hm, h₂.1.1.map_point] at h
    change none = some k at h
    cases h
  | some b =>
    rw [hm] at h
    exact ⟨b, rfl, h⟩

def assocId (M : AssocObj.{u}) : AssocHom M M :=
  ⟨⟨𝟙 M.2, fun _ a b ↦ a = b⟩, fun _ ↦ ⟨fun _ ↦ rfl, fun _ _ _ h₁ h₂ ↦ h₁.trans h₂,
    fun _ _ h _ ↦ h, fun a b ↦ Or.inl (Subtype.ext (Option.some.inj (a.2.trans b.2.symm)))⟩⟩

def assocComp {L M N : AssocObj.{u}} (h₁ : AssocHom L M) (h₂ : AssocHom M N) : AssocHom L N :=
  ⟨⟨h₁.1.1 ≫ h₂.1.1, fun k a b ↦
      let ma := assocLiftMid h₁ h₂ a
      let mb := assocLiftMid h₁ h₂ b
      (h₂.1.2 k ⟨ma.1, ma.2.2⟩ ⟨mb.1, mb.2.2⟩ ∧ ma.1 ≠ mb.1) ∨
      ∃ hab : ma.1 = mb.1, h₁.1.2 mb.1 ⟨a.1, hab ▸ ma.2.1⟩ ⟨b.1, mb.2.1⟩⟩, fun k ↦ by
    refine ⟨fun a ↦ Or.inr ⟨rfl, (h₁.2 _).1 _⟩, fun a b c hab hbc ↦ ?_, fun a b hab hba ↦ ?_,
      fun a b ↦ ?_⟩
    · rcases hab with ⟨h1, hne1⟩ | ⟨eq1, h1⟩ <;> rcases hbc with ⟨h2, hne2⟩ | ⟨eq2, h2⟩
      · left
        refine ⟨(h₂.2 k).2.1 _ _ _ h1 h2, fun heq ↦ hne1 ?_⟩
        exact congrArg Subtype.val ((h₂.2 k).2.2.1 _ _ h1 (assocRelCongr h₂ rfl rfl heq.symm h2))
      · left
        exact ⟨assocRelCongr h₂ rfl rfl eq2 h1, fun heq ↦ hne1 (heq.trans eq2.symm)⟩
      · left
        exact ⟨assocRelCongr h₂ rfl eq1.symm rfl h2, fun heq ↦ hne2 (eq1.symm.trans heq)⟩
      · right
        refine ⟨eq1.trans eq2, (h₁.2 _).2.1 _ _ _ (assocRelCongr h₁ eq2 rfl rfl h1) h2⟩
    · rcases hab with ⟨h1, hne1⟩ | ⟨eq1, h1⟩ <;> rcases hba with ⟨h2, hne2⟩ | ⟨eq2, h2⟩
      · exact False.elim (hne1 (congrArg Subtype.val ((h₂.2 k).2.2.1 _ _ h1 h2)))
      · exact False.elim (hne1 eq2.symm)
      · exact False.elim (hne2 eq1.symm)
      · have heq : (⟨a.1, (assocLiftMid h₁ h₂ a).2.1⟩ :
            { i : ULift.{u} (Fin L.2.arity) //
              h₁.1.1.toFun (some i) = some (assocLiftMid h₁ h₂ a).1 }) =
            ⟨b.1, eq2 ▸ (assocLiftMid h₁ h₂ b).2.1⟩ :=
          (h₁.2 _).2.2.1 _ _ (assocRelCongr h₁ eq1.symm rfl rfl h1) h2
        exact Subtype.ext (Subtype.mk.inj heq)
    · by_cases heq : (assocLiftMid h₁ h₂ a).1 = (assocLiftMid h₁ h₂ b).1
      · rcases (h₁.2 _).2.2.2 ⟨a.1, heq ▸ (assocLiftMid h₁ h₂ a).2.1⟩
            ⟨b.1, (assocLiftMid h₁ h₂ b).2.1⟩ with h | h
        · exact Or.inl (Or.inr ⟨heq, h⟩)
        · exact Or.inr (Or.inr ⟨heq.symm, assocRelCongr h₁ heq.symm rfl rfl h⟩)
      · rcases (h₂.2 k).2.2.2 ⟨(assocLiftMid h₁ h₂ a).1, (assocLiftMid h₁ h₂ a).2.2⟩
            ⟨(assocLiftMid h₁ h₂ b).1, (assocLiftMid h₁ h₂ b).2.2⟩ with h | h
        · exact Or.inl (Or.inl ⟨h, heq⟩)
        · exact Or.inr (Or.inl ⟨h, Ne.symm heq⟩)⟩

theorem assocComp_assoc_rel {K L M N : AssocObj.{u}}
    (h₁ : AssocHom K L) (h₂ : AssocHom L M) (h₃ : AssocHom M N)
    (k : ULift.{u} (Fin N.2.arity))
    (a b : { i : ULift.{u} (Fin K.2.arity) //
      ((h₁.1.1 ≫ h₂.1.1) ≫ h₃.1.1).toFun (some i) = some k }) :
    (assocComp (assocComp h₁ h₂) h₃).1.2 k a b ↔
      (assocComp h₁ (assocComp h₂ h₃)).1.2 k a b := by
  let get1 := assocLiftMid h₁ (assocComp h₂ h₃) (k := k)
  let get2 := assocLiftMid (assocComp h₁ h₂) h₃ (k := k)
  have hrel : ∀ x, h₂.1.1.toFun (some (get1 x).1) = some (get2 x).1 := fun x ↦ by
    have h := (get2 x).2.1
    change h₂.1.1.toFun (h₁.1.1.toFun (some x.1)) = some (get2 x).1 at h
    rwa [(get1 x).2.1] at h
  have h12 : ∀ (x : { i : ULift.{u} (Fin K.2.arity) //
      ((h₁.1.1 ≫ h₂.1.1) ≫ h₃.1.1).toFun (some i) = some k })
      (m : ULift.{u} (Fin M.2.arity))
      (hx : (h₁.1.1 ≫ h₂.1.1).toFun (some x.1) = some m),
      (assocLiftMid h₁ h₂ ⟨x.1, hx⟩).1 = (get1 x).1 := fun x m hx ↦
    Option.some.inj ((assocLiftMid h₁ h₂ ⟨x.1, hx⟩).2.1.symm.trans (get1 x).2.1)
  have h23 : ∀ (x : { i : ULift.{u} (Fin K.2.arity) //
      ((h₁.1.1 ≫ h₂.1.1) ≫ h₃.1.1).toFun (some i) = some k })
      (hx : (h₂.1.1 ≫ h₃.1.1).toFun (some (get1 x).1) = some k),
      (assocLiftMid h₂ h₃ ⟨(get1 x).1, hx⟩).1 = (get2 x).1 := fun x hx ↦
    Option.some.inj ((assocLiftMid h₂ h₃ ⟨(get1 x).1, hx⟩).2.1.symm.trans (hrel x))
  constructor
  · rintro (⟨h3, hne2⟩ | ⟨eq2, ⟨h2, hne1⟩ | ⟨eq1, h1⟩⟩)
    · left
      refine ⟨Or.inl ⟨assocRelCongr h₃ rfl (h23 a _).symm (h23 b _).symm h3,
        fun h ↦ hne2 ((h23 a _).symm.trans (h.trans (h23 b _)))⟩,
        fun eq1 ↦ hne2 (Option.some.inj (by rw [← hrel a, eq1, hrel b]))⟩
    · left
      refine ⟨Or.inr ⟨(h23 a _).trans (eq2.trans (h23 b _).symm),
        assocRelCongr h₂ (h23 b _).symm (h12 a _ _) (h12 b _ _) h2⟩,
        fun eq1 ↦ hne1 ((h12 a _ _).trans (eq1.trans (h12 b _ _).symm))⟩
    · right
      exact ⟨(h12 a _ _).symm.trans (eq1.trans (h12 b _ _)),
        assocRelCongr h₁ (h12 b _ _) rfl rfl h1⟩
  · rintro (⟨⟨h3, hne2⟩ | ⟨eq2, h2⟩, hne1⟩ | ⟨eq1, h1⟩)
    · left
      exact ⟨assocRelCongr h₃ rfl (h23 a _) (h23 b _) h3,
        fun h ↦ hne2 ((h23 a _).trans (h.trans (h23 b _).symm))⟩
    · right
      have eq2' : (get2 a).1 = (get2 b).1 := (h23 a _).symm.trans (eq2.trans (h23 b _))
      exact ⟨eq2', Or.inl ⟨assocRelCongr h₂ (h23 b _) (h12 a _ _).symm (h12 b _ _).symm h2,
        fun h ↦ hne1 ((h12 a _ _).symm.trans (h.trans (h12 b _ _)))⟩⟩
    · right
      have eq2' : (get2 a).1 = (get2 b).1 := Option.some.inj (by rw [← hrel a, eq1, hrel b])
      exact ⟨eq2', Or.inr ⟨(h12 a _ _).trans (eq1.trans (h12 b _ _).symm),
        assocRelCongr h₁ (h12 b _ _).symm rfl rfl h1⟩⟩

instance instSmallCategoryAssocObj : SmallCategory AssocObj.{u} where
  Hom := AssocHom
  id := assocId
  comp := assocComp
  id_comp {M N} h := Subtype.ext (Sigma.ext (Category.id_comp h.1.1) (by
    refine heq_of_eq (funext fun k ↦ funext fun a ↦ funext fun b ↦ propext ?_)
    have hmid : ∀ x : { i : ULift.{u} (Fin M.2.arity) // (𝟙 M.2 ≫ h.1.1).toFun (some i) = some k },
        (assocLiftMid (assocId M) h x).1 = x.1 := fun x ↦
      Option.some.inj (assocLiftMid (assocId M) h x).2.1.symm
    constructor
    · rintro (⟨h2, _⟩ | ⟨_, h1⟩)
      · exact assocRelCongr h rfl (hmid a) (hmid b) h2
      · have hab : a.1 = b.1 := Subtype.mk.inj h1
        exact (Subtype.ext hab) ▸ (h.2 k).1 a
    · intro h2
      by_cases hne : a.1 = b.1
      · right
        refine ⟨(hmid a).trans (hne.trans (hmid b).symm), Subtype.ext hne⟩
      · left
        exact ⟨assocRelCongr h rfl (hmid a).symm (hmid b).symm h2,
          fun heq ↦ hne ((hmid a).symm.trans (heq.trans (hmid b)))⟩))
  comp_id {M N} h := Subtype.ext (Sigma.ext (Category.comp_id h.1.1) (by
    refine heq_of_eq (funext fun k ↦ funext fun a ↦ funext fun b ↦ propext ?_)
    have hmid : ∀ x : { i : ULift.{u} (Fin M.2.arity) // (h.1.1 ≫ 𝟙 N.2).toFun (some i) = some k },
        (assocLiftMid h (assocId N) x).1 = k := fun x ↦
      Option.some.inj (assocLiftMid h (assocId N) x).2.2
    constructor
    · rintro (⟨_, hne⟩ | ⟨_, h1⟩)
      · exact False.elim (hne ((hmid a).trans (hmid b).symm))
      · exact assocRelCongr h (hmid b) rfl rfl h1
    · intro h1
      exact Or.inr ⟨(hmid a).trans (hmid b).symm, assocRelCongr h (hmid b).symm rfl rfl h1⟩))
  assoc {K L M N} h₁ h₂ h₃ := Subtype.ext (Sigma.ext (Category.assoc h₁.1.1 h₂.1.1 h₃.1.1)
    (heq_of_eq (funext fun k ↦ funext fun a ↦ funext fun b ↦
      propext (assocComp_assoc_rel h₁ h₂ h₃ k a b))))

def LMObj : Type u := Σ M : AssocObj.{u}, Set (ULift.{u} (Fin M.2.arity))

def LMHom (A B : LMObj.{u}) : Type u :=
  { h : AssocHom A.1 B.1 //
    (∀ i ∈ A.2, ∀ j, h.1.1.toFun (some i) = some j → j ∈ B.2) ∧
    (∀ j ∈ B.2,
      (∃! i : { i : ULift.{u} (Fin A.1.2.arity) // h.1.1.toFun (some i) = some j }, i.1 ∈ A.2) ∧
      (∀ i : { i : ULift.{u} (Fin A.1.2.arity) // h.1.1.toFun (some i) = some j }, i.1 ∈ A.2 →
        ∀ x, h.1.2 j x i)) }

instance instSmallCategoryLMObj : SmallCategory LMObj.{u} where
  Hom := LMHom
  id A := ⟨assocId A.1,
    fun i hi j hj ↦ Option.some.inj hj ▸ hi,
    fun j hj ↦ ⟨⟨⟨j, rfl⟩, hj, fun x _ ↦ Subtype.ext (Option.some.inj x.2)⟩,
      fun i _ x ↦ Subtype.ext (Option.some.inj (x.2.trans i.2.symm))⟩⟩
  comp {A B C} h₁ h₂ := ⟨assocComp h₁.1 h₂.1,
    fun i hi k hk ↦ by
      change h₂.1.1.1.toFun (h₁.1.1.1.toFun (some i)) = some k at hk
      cases hm : h₁.1.1.1.toFun (some i) with
      | none => rw [hm, h₂.1.1.1.map_point] at hk; change none = some k at hk; cases hk
      | some j => rw [hm] at hk; exact h₂.2.1 j (h₁.2.1 i hi j hm) k hk,
    fun k hk ↦ by
      obtain ⟨⟨b, hbS, hbU⟩, hbMax⟩ := h₂.2.2 k hk
      obtain ⟨⟨a, haR, haU⟩, haMax⟩ := h₁.2.2 b.1 hbS
      have ha_comp : (h₁.1.1.1 ≫ h₂.1.1.1).toFun (some a.1) = some k := by
        change h₂.1.1.1.toFun (h₁.1.1.1.toFun (some a.1)) = some k
        rw [a.2, b.2]
      refine ⟨⟨⟨a.1, ha_comp⟩, haR, fun x hxR ↦ ?_⟩, fun i hiR x ↦ ?_⟩
      · have hx := x.2
        change h₂.1.1.1.toFun (h₁.1.1.1.toFun (some x.1)) = some k at hx
        cases hm : h₁.1.1.1.toFun (some x.1) with
        | none => rw [hm, h₂.1.1.1.map_point] at hx; change none = some k at hx; cases hx
        | some y =>
          rw [hm] at hx
          have hyb : (⟨y, hx⟩ : { y : ULift.{u} (Fin B.1.2.arity) //
              h₂.1.1.1.toFun (some y) = some k }) = b := hbU ⟨y, hx⟩ (h₁.2.1 x.1 hxR y hm)
          have hxa : (⟨x.1, hm.trans (congrArg some (congrArg Subtype.val hyb))⟩ :
              { i : ULift.{u} (Fin A.1.2.arity) // h₁.1.1.1.toFun (some i) = some b.1 }) = a :=
            haU _ hxR
          exact Subtype.ext (Subtype.mk.inj hxa)
      · have hx := x.2
        have hi := i.2
        change h₂.1.1.1.toFun (h₁.1.1.1.toFun (some x.1)) = some k at hx
        change h₂.1.1.1.toFun (h₁.1.1.1.toFun (some i.1)) = some k at hi
        cases hmx : h₁.1.1.1.toFun (some x.1) with
        | none => rw [hmx, h₂.1.1.1.map_point] at hx; change none = some k at hx; cases hx
        | some yx =>
          cases hmi : h₁.1.1.1.toFun (some i.1) with
          | none => rw [hmi, h₂.1.1.1.map_point] at hi; change none = some k at hi; cases hi
          | some yi =>
            rw [hmx] at hx; rw [hmi] at hi
            have hyiS : yi ∈ B.2 := h₁.2.1 i.1 hiR yi hmi
            have hmidx : (assocLiftMid h₁.1 h₂.1 x).1 = yx :=
              Option.some.inj ((assocLiftMid h₁.1 h₂.1 x).2.1.symm.trans hmx)
            have hmidi : (assocLiftMid h₁.1 h₂.1 i).1 = yi :=
              Option.some.inj ((assocLiftMid h₁.1 h₂.1 i).2.1.symm.trans hmi)
            by_cases heq : yx = yi
            · right
              refine ⟨hmidx.trans (heq.trans hmidi.symm), ?_⟩
              have hyib : yi = b.1 := congrArg Subtype.val (hbU ⟨yi, hi⟩ hyiS)
              have hmax := haMax ⟨i.1, by rw [hmi, hyib]⟩ hiR ⟨x.1, by rw [hmx, heq, hyib]⟩
              exact assocRelCongr h₁.1 (hmidi.trans hyib).symm rfl rfl hmax
            · left
              refine ⟨?_, fun h ↦ heq (hmidx.symm.trans (h.trans hmidi))⟩
              have hmax := hbMax ⟨yi, hi⟩ hyiS ⟨yx, hx⟩
              exact assocRelCongr h₂.1 rfl hmidx.symm hmidi.symm hmax⟩
  id_comp h := Subtype.ext (instSmallCategoryAssocObj.id_comp h.1)
  comp_id h := Subtype.ext (instSmallCategoryAssocObj.comp_id h.1)
  assoc h₁ h₂ h₃ := Subtype.ext (instSmallCategoryAssocObj.assoc h₁.1 h₂.1 h₃.1)

end IdempotentObjectLocalization

/-- Higher Algebra, Proposition 4.8.2.4 (September 2017, pp. 717–718).

Let `C⊗ ⟶ Assoc⊗` be a monoidal ∞-category with underlying ∞-category `C`, unit object `1 ∈ C`,
tensor product `T : C ⊗ C ⟶ C`, and a morphism `e : 1 ⟶ E` in `C`. Then the following three
conditions are equivalent:
1. `e` exhibits `E` as an idempotent object of `C` (Definition 4.8.2.1): both `id_E ⊗ e` and
   `e ⊗ id_E` are equivalences in `C`.
2. For every ∞-category `M` left-tensored over `C⊗` (via a coCartesian fibration of ∞-operads
   `q : O⊗ ⟶ LM⊗` extending `C⊗ ⟶ Assoc⊗`) with action `act : C ⊗ M ⟶ M`, the functor
   `l_E = E ⊗ - : M ⟶ M` admits a natural transformation `η : id_M ⟶ l_E` induced by `e`
   (compatible with `e ⊗ id_M : 1 ⊗ - ⟶ E ⊗ -` via a natural equivalence `id_M ≃ 1 ⊗ -`)
   whose two whiskerings `l_E(η)` and `η_{l_E}` are pointwise equivalences (i.e., `η` exhibits
   `l_E` as a localization functor on `M` by HTT Proposition 5.2.7.4).
3. For `M = C` with left tensor product `l_E = E ⊗ - : C ⟶ C`, `e` induces a natural
   transformation `η : id_C ⟶ l_E` exhibiting `l_E` as a localization functor on `C`.

Here `Assoc⊗` and `LM⊗` are the nerves of the categories of Remark 4.1.1.4 and Notation 4.2.1.6.
In condition (2), the source prints "every ∞-category `M`", meaning every ∞-category left-tensored
over `C⊗`. -/
def idempotentObjectLocalization : Prop :=
  let inert {M N : FinitePointed.{u}} (f : M ⟶ N) : Prop :=
    ∀ i : ULift.{u} (Fin N.arity), ∃! x : Option (ULift.{u} (Fin M.arity)), f.toFun x = some i
  let ρ (N : FinitePointed.{u}) (i : ULift.{u} (Fin N.arity)) : N ⟶ FinitePointed.obj 1 :=
    ⟨fun x ↦ if x = some i then some ⟨0⟩ else none, by simp⟩
  let β (N : FinitePointed.{u}) : N ⟶ FinitePointed.obj 1 := ⟨Option.map fun _ ↦ ⟨0⟩, rfl⟩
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
  let isOperadCocartesianFibration {X O : SSet.{u}} [X.Quasicategory]
      (r : O ⟶ FinitePointed.nerve.{u}) (p : X ⟶ O) : Prop :=
    IsCocartesianFibration p ∧ isInfinityOperad X (p ≫ r)
  let assocForget : IdempotentObjectLocalization.AssocObj.{u} ⥤ FinitePointed.{u} :=
    { obj := fun M ↦ M.2
      map := fun h ↦ h.1.1
      map_id := fun _ ↦ rfl
      map_comp := fun _ _ ↦ rfl }
  let lmForget : IdempotentObjectLocalization.LMObj.{u} ⥤ FinitePointed.{u} :=
    { obj := fun A ↦ A.1.2
      map := fun (h : IdempotentObjectLocalization.LMHom _ _) ↦ h.1.1.1
      map_id := fun _ ↦ rfl
      map_comp := fun _ _ ↦ rfl }
  let assocToLM :
      IdempotentObjectLocalization.AssocObj.{u} ⥤ IdempotentObjectLocalization.LMObj.{u} :=
    { obj := fun M ↦ ⟨M, ∅⟩
      map := fun (h : IdempotentObjectLocalization.AssocHom _ _) ↦
        (⟨h, fun _ hi ↦ False.elim hi, fun _ hj ↦ False.elim hj⟩ :
          IdempotentObjectLocalization.LMHom _ _)
      map_id := fun _ ↦ rfl
      map_comp := fun _ _ ↦ rfl }
  let assocOperad : SSet.{u} := nerve IdempotentObjectLocalization.AssocObj.{u}
  let assocMap : assocOperad ⟶ FinitePointed.nerve.{u} := nerveMap assocForget
  let lmOperad : SSet.{u} := nerve IdempotentObjectLocalization.LMObj.{u}
  let lmMap : lmOperad ⟶ FinitePointed.nerve.{u} := nerveMap lmForget
  let assocIncl : assocOperad ⟶ lmOperad := nerveMap assocToLM
  let aObj (n : ℕ) : IdempotentObjectLocalization.AssocObj.{u} :=
    (PUnit.unit, FinitePointed.obj n)
  let assocU0 : aObj 0 ⟶ aObj 1 :=
    (⟨⟨β (FinitePointed.obj 0), fun _ a _ ↦ False.elim a.1.down.elim0⟩,
      fun _ ↦ ⟨fun a ↦ False.elim a.1.down.elim0, fun a ↦ False.elim a.1.down.elim0,
        fun a ↦ False.elim a.1.down.elim0, fun a ↦ False.elim a.1.down.elim0⟩⟩ :
      IdempotentObjectLocalization.AssocHom (aObj 0) (aObj 1))
  let assocRho (i : ULift.{u} (Fin 2)) : aObj 2 ⟶ aObj 1 :=
    (⟨⟨ρ (FinitePointed.obj 2) i, fun _ a b ↦ a = b⟩, fun _ ↦
      ⟨fun _ ↦ rfl, fun _ _ _ h₁ h₂ ↦ h₁.trans h₂, fun _ _ h _ ↦ h, fun a b ↦ Or.inl (by
        apply Subtype.ext
        have ha := a.2; have hb := b.2
        dsimp only [ρ] at ha hb
        by_cases h1 : some a.1 = some i
        · by_cases h2 : some b.1 = some i
          · exact Option.some.inj (h1.trans h2.symm)
          · simp [h2] at hb
        · simp [h1] at ha)⟩⟩ :
      IdempotentObjectLocalization.AssocHom (aObj 2) (aObj 1))
  let assocM2 : aObj 2 ⟶ aObj 1 :=
    (⟨⟨β (FinitePointed.obj 2), fun _ a b ↦ a.1.down ≤ b.1.down⟩, fun _ ↦
      ⟨fun _ ↦ le_refl _, fun _ _ _ h₁ h₂ ↦ le_trans h₁ h₂,
        fun _ _ h₁ h₂ ↦ Subtype.ext (ULift.ext (le_antisymm h₁ h₂)),
        fun _ _ ↦ le_total _ _⟩⟩ :
      IdempotentObjectLocalization.AssocHom (aObj 2) (aObj 1))
  let lmA : IdempotentObjectLocalization.LMObj.{u} := ⟨aObj 1, ∅⟩
  let lmM : IdempotentObjectLocalization.LMObj.{u} := ⟨aObj 1, Set.univ⟩
  let lmAM : IdempotentObjectLocalization.LMObj.{u} := ⟨aObj 2, {⟨1⟩}⟩
  let lmRhoA : lmAM ⟶ lmA :=
    (⟨assocRho ⟨0⟩, ⟨
      fun i hi j hj ↦ (by
        have hi' : i = ⟨1⟩ := Set.mem_singleton_iff.mp hi
        subst hi'
        dsimp only [assocRho, ρ] at hj
        cases hj),
      fun _ hj ↦ False.elim hj⟩⟩ : IdempotentObjectLocalization.LMHom lmAM lmA)
  let lmRhoM : lmAM ⟶ lmM :=
    (⟨assocRho ⟨1⟩, ⟨
      fun _ _ _ _ ↦ trivial,
      fun j _ ↦ by
        have hj0 : j = ⟨0⟩ := ULift.ext (Subsingleton.elim _ _)
        subst hj0
        refine ⟨⟨⟨⟨1⟩, by simp [assocRho, ρ]⟩, Set.mem_singleton_iff.mpr rfl,
          fun x hx ↦ Subtype.ext (Set.mem_singleton_iff.mp hx)⟩, fun i _ x ↦ ?_⟩
        have hx := x.2; have hi := i.2
        dsimp only [assocRho, ρ] at hx hi
        apply Subtype.ext
        by_cases h1 : some x.1 = some ⟨1⟩
        · by_cases h2 : some i.1 = some ⟨1⟩
          · exact Option.some.inj (h1.trans h2.symm)
          · simp [h2] at hi
        · simp [h1] at hx⟩⟩ : IdempotentObjectLocalization.LMHom lmAM lmM)
  let lmMu : lmAM ⟶ lmM :=
    (⟨assocM2, ⟨
      fun _ _ _ _ ↦ trivial,
      fun j _ ↦ by
        have hj0 : j = ⟨0⟩ := ULift.ext (Subsingleton.elim _ _)
        subst hj0
        refine ⟨⟨⟨⟨1⟩, rfl⟩, Set.mem_singleton_iff.mpr rfl,
          fun x hx ↦ Subtype.ext (Set.mem_singleton_iff.mp hx)⟩, fun i hi x ↦ ?_⟩
        have hi' : i.1 = ⟨1⟩ := Set.mem_singleton_iff.mp hi
        dsimp only [assocM2]
        rw [hi']; exact Fin.is_le x.1.down⟩⟩ : IdempotentObjectLocalization.LMHom lmAM lmM)
  let fiber {X S : SSet.{u}} (p : X ⟶ S) (T : S _⦋0⦌) : SSet.{u} :=
    pullback p (SSet.const T : (Δ[0] : SSet.{u}) ⟶ S)
  let inc {X S : SSet.{u}} (p : X ⟶ S) (T : S _⦋0⦌) : fiber p T ⟶ X := pullback.fst _ _
  let induced {X S : SSet.{u}} (p : X ⟶ S) {T T' : S _⦋0⦌} (g : Edge T T')
      (F : fiber p T ⟶ fiber p T') : Prop :=
    ∃ H : fiber p T ⊗ Δ[1] ⟶ X,
      ι₀ ≫ H = inc p T ∧ ι₁ ≫ H = F ≫ inc p T' ∧
      H ≫ p = snd _ _ ≫ SSet.yonedaEquiv.symm g.edge ∧
      ∀ c : (fiber p T) _⦋0⦌, IsCocartesianEdge p (lift (SSet.const c) (𝟙 _) ≫ H)
  let edgeOf {C : Type u} [SmallCategory C] {x y : C} (f : x ⟶ y) :
      @Edge (nerve C) (ComposableArrows.mk₀ x) (ComposableArrows.mk₀ y) :=
    Edge.mk (ComposableArrows.mk₁ f) (ComposableArrows.ext₀ rfl) (ComposableArrows.ext₀ rfl)
  let isUnit {X : SSet.{u}} (p : X ⟶ assocOperad)
      (u : (fiber p (ComposableArrows.mk₀ (aObj 1))) _⦋0⦌) : Prop :=
    ∃ (x₀ : (fiber p (ComposableArrows.mk₀ (aObj 0))) _⦋0⦌)
      (d : Edge ((inc p _).app (op ⦋0⦌) x₀) ((inc p _).app (op ⦋0⦌) u)),
      p.app (op ⦋1⦌) d.edge = ComposableArrows.mk₁ assocU0 ∧
      IsCocartesianEdge p (SSet.yonedaEquiv.symm d.edge)
  let isTensorAssoc {X : SSet.{u}} (p : X ⟶ assocOperad)
      (T : fiber p (ComposableArrows.mk₀ (aObj 1)) ⊗ fiber p (ComposableArrows.mk₀ (aObj 1)) ⟶
           fiber p (ComposableArrows.mk₀ (aObj 1))) : Prop :=
    ∃ (F₀ F₁ L : fiber p (ComposableArrows.mk₀ (aObj 2)) ⟶
        fiber p (ComposableArrows.mk₀ (aObj 1))),
      induced p (edgeOf (assocRho ⟨0⟩)) F₀ ∧
      induced p (edgeOf (assocRho ⟨1⟩)) F₁ ∧
      induced p (edgeOf assocM2) L ∧
      AreHomotopic (lift F₀ F₁ ≫ T) L
  let isAction {O : SSet.{u}} (q : O ⟶ lmOperad)
      (act : fiber q (ComposableArrows.mk₀ lmA) ⊗ fiber q (ComposableArrows.mk₀ lmM) ⟶
             fiber q (ComposableArrows.mk₀ lmM)) : Prop :=
    ∃ (FA : fiber q (ComposableArrows.mk₀ lmAM) ⟶ fiber q (ComposableArrows.mk₀ lmA))
      (FM L : fiber q (ComposableArrows.mk₀ lmAM) ⟶ fiber q (ComposableArrows.mk₀ lmM)),
      induced q (edgeOf (C := IdempotentObjectLocalization.LMObj.{u}) lmRhoA) FA ∧
      induced q (edgeOf (C := IdempotentObjectLocalization.LMObj.{u}) lmRhoM) FM ∧
      induced q (edgeOf (C := IdempotentObjectLocalization.LMObj.{u}) lmMu) L ∧
      AreHomotopic (lift FA FM ≫ act) L
  let isInducedUnit {C M : SSet.{u}} (act : C ⊗ M ⟶ M) {u E : C _⦋0⦌} (e : Edge u E)
      (η : LocalizationUnit (lift (SSet.const E) (𝟙 M) ≫ act)) : Prop :=
    let l1 : M ⟶ M := lift (SSet.const u) (𝟙 M) ≫ act
    let He : M ⊗ Δ[1] ⟶ M := lift (snd M Δ[1] ≫ SSet.yonedaEquiv.symm e.edge) (fst M Δ[1]) ≫ act
    ∃ α : SSet.Homotopy (𝟙 M) l1,
      (∀ m : M _⦋0⦌, IsEquivalenceEdge (lift (SSet.const m) (𝟙 (Δ[1] : SSet.{u})) ≫ α.h)) ∧
      ∀ m : M _⦋0⦌,
        ∃ (eα : Edge m (l1.app (op ⦋0⦌) m))
          (eH : Edge (l1.app (op ⦋0⦌) m) ((lift (SSet.const E) (𝟙 M) ≫ act).app (op ⦋0⦌) m)),
          SSet.yonedaEquiv.symm eα.edge = lift (SSet.const m) (𝟙 (Δ[1] : SSet.{u})) ≫ α.h ∧
          SSet.yonedaEquiv.symm eH.edge = lift (SSet.const m) (𝟙 (Δ[1] : SSet.{u})) ≫ He ∧
          Nonempty (Edge.CompStruct eα eH (η.app m))
  ∀ (X : SSet.{u}) [X.Quasicategory] (p : X ⟶ assocOperad),
    isOperadCocartesianFibration assocMap p →
    let C : SSet.{u} := fiber p (ComposableArrows.mk₀ (aObj 1))
    ∀ (unit E : C _⦋0⦌) (e : Edge unit E) (T : C ⊗ C ⟶ C),
      isUnit p unit → isTensorAssoc p T →
      let eMap : (Δ[1] : SSet.{u}) ⟶ C := SSet.yonedaEquiv.symm e.edge
      let cond1 : Prop :=
        IsEquivalenceEdge (lift (SSet.const E) eMap ≫ T) ∧
        IsEquivalenceEdge (lift eMap (SSet.const E) ≫ T)
      let cond2 : Prop :=
        ∀ (O : SSet.{u}) [O.Quasicategory] (q : O ⟶ lmOperad),
          isOperadCocartesianFibration lmMap q →
          ∀ (iso : X ≅ pullback q assocIncl) (hiso : iso.hom ≫ pullback.snd q assocIncl = p),
          let CA : SSet.{u} := fiber q (ComposableArrows.mk₀ lmA)
          let M : SSet.{u} := fiber q (ComposableArrows.mk₀ lmM)
          let toCA : C ⟶ CA :=
            pullback.lift (inc p _ ≫ iso.hom ≫ pullback.fst q assocIncl) (pullback.snd p _) (by
              rw [Category.assoc, Category.assoc, pullback.condition, ← Category.assoc iso.hom,
                hiso]
              have h1 : inc p (ComposableArrows.mk₀ (aObj 1)) ≫ p =
                  pullback.snd p _ ≫ SSet.const _ := pullback.condition
              rw [← Category.assoc, h1, Category.assoc]
              exact congrArg (pullback.snd p _ ≫ ·)
                (SSet.const_comp (ComposableArrows.mk₀ (aObj 1) : assocOperad _⦋0⦌) assocIncl))
          ∀ act : CA ⊗ M ⟶ M, isAction q act →
            ∃ η : LocalizationUnit (lift (SSet.const (toCA.app (op ⦋0⦌) E)) (𝟙 M) ≫ act),
              isInducedUnit act (e.map toCA) η ∧ η.HasInvertibleWhiskerings
      let cond3 : Prop :=
        ∃ η : LocalizationUnit (lift (SSet.const E) (𝟙 C) ≫ T),
          isInducedUnit T e η ∧ η.HasInvertibleWhiskerings
      (cond1 ↔ cond2) ∧ (cond1 ↔ cond3)

end HASpec
