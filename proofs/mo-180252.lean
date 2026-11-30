import OMAStatements.S_mo_180252

/-!
# Universal maps of posets need not be closed under composition

The two maps are the first projection from a seven-point subposet of the
product and a map from a five-point fence to a four-point star. The second
projection avoids their composition at every vertex.

Source: https://mathoverflow.net/questions/180252
-/

namespace OMA.Solution180252

open OMA.S_mo_180252

inductive Y
  | a | b | c | d | e
  deriving DecidableEq

inductive Z
  | o | i | j | k
  deriving DecidableEq

instance : Fintype Y :=
  ⟨{.a,.b,.c,.d,.e}, by intro x; cases x <;> decide⟩

instance : Fintype Z :=
  ⟨{.o,.i,.j,.k}, by intro x; cases x <;> decide⟩

def yLE : Y → Y → Bool
  | .a, .c | .b, .c | .b, .d | .a, .e => true
  | x, y => decide (x = y)

def zLE : Z → Z → Bool
  | .o, _ => true
  | x, y => decide (x = y)

instance : PartialOrder Y where
  le x y := yLE x y = true
  le_refl := by decide
  le_trans := by decide
  le_antisymm := by decide

instance : PartialOrder Z where
  le x y := zLE x y = true
  le_refl := by decide
  le_trans := by decide
  le_antisymm := by decide

instance : DecidableLE Y := fun x y => inferInstanceAs (Decidable (yLE x y = true))
instance : DecidableLE Z := fun x y => inferInstanceAs (Decidable (zLE x y = true))

def gval : Y → Z
  | .a | .b => .o
  | .c => .i
  | .d => .j
  | .e => .k

def g : Y →o Z where
  toFun := gval
  monotone' := by change ∀ ⦃x y : Y⦄, x ≤ y → gval x ≤ gval y; decide

/-- The seven points form an induced subposet of the product. -/
def points : Finset (Y × Z) :=
  {(.a,.j), (.b,.k), (.c,.o), (.c,.j), (.c,.k), (.d,.k), (.e,.j)}

abbrev X := {p : Y × Z // p ∈ points}

def f : X →o Y := ⟨fun x => x.val.1, fun _ _ h => h.1⟩
def h : X →o Z := ⟨fun x => x.val.2, fun _ _ h => h.2⟩

private theorem leftBranch : ∀ p q r : Y, p ≠ .a → q ≠ .c → r ≠ .e →
    p ≤ q → p ≤ r → q = .b ∨ q = .d := by decide

private theorem rightBranch : ∀ p q r : Y, p ≠ .b → q ≠ .c → r ≠ .d →
    p ≤ q → p ≤ r → q = .a ∨ q = .e := by decide

private theorem noLower : ∀ x y z : Y, (y = .b ∨ y = .d) → (z = .a ∨ z = .e) →
    x ≤ y → x ≤ z → False := by decide

theorem hf : Universal f := by
  intro t
  by_contra! hn
  let aj : X := ⟨(.a,.j), by decide⟩
  let bk : X := ⟨(.b,.k), by decide⟩
  let co : X := ⟨(.c,.o), by decide⟩
  let cj : X := ⟨(.c,.j), by decide⟩
  let ck : X := ⟨(.c,.k), by decide⟩
  let dk : X := ⟨(.d,.k), by decide⟩
  let ej : X := ⟨(.e,.j), by decide⟩
  have hl := leftBranch (t aj) (t cj) (t ej) (hn aj) (hn cj) (hn ej)
    (t.monotone (show aj ≤ cj by decide)) (t.monotone (show aj ≤ ej by decide))
  have hr := rightBranch (t bk) (t ck) (t dk) (hn bk) (hn ck) (hn dk)
    (t.monotone (show bk ≤ ck by decide)) (t.monotone (show bk ≤ dk by decide))
  exact noLower (t co) (t cj) (t ck) hl hr
    (t.monotone (show co ≤ cj by decide)) (t.monotone (show co ≤ ck by decide))

private theorem starForcesCoincidence :
    ∀ a b c d e : Z, a ≠ .o → b ≠ .o → c ≠ .i → d ≠ .j → e ≠ .k →
      a ≤ c → b ≤ c → b ≤ d → a ≤ e → False := by decide

theorem hg : Universal g := by
  intro t
  by_contra! hn
  exact starForcesCoincidence (t .a) (t .b) (t .c) (t .d) (t .e)
    (hn .a) (hn .b) (hn .c) (hn .d) (hn .e)
    (t.monotone (show Y.a ≤ .c by decide)) (t.monotone (show Y.b ≤ .c by decide))
    (t.monotone (show Y.b ≤ .d by decide)) (t.monotone (show Y.a ≤ .e by decide))

theorem hgf : ¬ Universal (g.comp f) := by
  intro hg'
  obtain ⟨x, hx⟩ := hg' h
  have avoid : ∀ p ∈ points, p.2 ≠ gval p.1 := by decide
  exact avoid x.val x.property hx

end OMA.Solution180252

open OMA.S_mo_180252

private def liftOrderMap.{u,v} {X Y : Type} [PartialOrder X] [PartialOrder Y] (f : X →o Y) :
    ULift.{u} X →o ULift.{v} Y where
  toFun x := ⟨f x.down⟩
  monotone' _ _ h := f.monotone h

private def lowerOrderMap.{u,v} {X Y : Type} [PartialOrder X] [PartialOrder Y]
    (k : ULift.{u} X →o ULift.{v} Y) : X →o Y where
  toFun x := (k ⟨x⟩).down
  monotone' _ _ h := k.monotone h

private theorem universal_lift.{u,v} {X Y : Type} [PartialOrder X] [PartialOrder Y]
    (f : X →o Y) : Universal (liftOrderMap.{u,v} f) ↔ Universal f := by
  constructor
  · intro h k
    obtain ⟨x, hx⟩ := h (liftOrderMap.{u,v} k)
    exact ⟨x.down, congrArg ULift.down hx⟩
  · intro h k
    obtain ⟨x, hx⟩ := h (lowerOrderMap k)
    exact ⟨⟨x⟩, congrArg ULift.up hx⟩

private theorem fromFiniteCounterexample.{u,v,w} {X Y Z : Type}
    [PartialOrder X] [PartialOrder Y] [PartialOrder Z] (f : X →o Y) (g : Y →o Z)
    (hf : Universal f) (hg : Universal g) (hgf : ¬ Universal (g.comp f)) :
    type_of% @OMA.S_mo_180252.main.{u,v,w} := by
  intro h
  apply hgf
  apply (universal_lift.{u,w} (g.comp f)).mp
  exact h (ULift.{u} X) (ULift.{v} Y) (ULift.{w} Z) (liftOrderMap.{u,v} f)
    (liftOrderMap.{v,w} g) ((universal_lift.{u,v} f).mpr hf) ((universal_lift.{v,w} g).mpr hg)

open OMA.Solution180252 in
theorem OMA.solution : type_of% @OMA.S_mo_180252.main := by
  exact fromFiniteCounterexample f g hf hg hgf
