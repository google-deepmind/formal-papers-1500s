/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Set.Function
public import Mathlib.Order.Monotone.Defs
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic

public section

namespace Papers.tartaglia_nova_scientia_1537

/-!
# Niccolò Tartaglia, *La Nova Scientia* (1537/1558), Libro Primo

Formalization of the axiomatic kinematics and ballistics of Book I of Tartaglia's
*La Nova Scientia*:
- Definitions I–XIIII (`Diffinitione prima` – `Diffinitione XIIII`),
- Suppositions I–V (`Suppositione prima` – `Suppositione V`),
- Common Notions I–IV (`Comune sententie prima` – `quarta`),
- Propositions I–VI (`Propositione prima` – `Propositione VI`) and all four Corollaries,
- A concrete real-valued constant-acceleration kinematic model (`kinematicModel`) proving
  consistency and non-vacuity of the full axiomatic system.
-/

/-- **Diffinitione III**: An instant (`instante`) is indivisible, like a geometric point in
magnitudes, serving as the boundary between past and future intervals of time or motion. -/
abbrev Instant : Type := ℝ

/-- **Diffinitione IIII**: A finite interval bounded by two instants (`li termini del quale son
dui istanti`). -/
@[expose] def TimeInterval (t₁ t₂ : Instant) : Set Instant := Set.Icc t₁ t₂

/-- Membership characterization for `TimeInterval`. -/
lemma mem_timeInterval_iff {t₁ t₂ t : Instant} : t ∈ TimeInterval t₁ t₂ ↔ t₁ ≤ t ∧ t ≤ t₂ :=
  Iff.rfl

/-- Axiomatic kinematic system of Tartaglia's *La Nova Scientia*, Libro Primo, packaging
Definitions I–XIIII, Suppositions I–V, and Common Notions I–IV. -/
structure TartagliaSystem where
  /-- **Diffinitione I**: Type of equally heavy bodies (`corpi egualmente gravi`) whose matter
  and form (ideally spherical) suffer no sensible air resistance in any motion. -/
  Body : Type
  /-- **Diffinitione II**: Similarity and equality relation (`simili et eguali`) on equally heavy
  bodies, having no substantial or accidental difference. -/
  simBodySet : Set (Body × Body)
  /-- Reflexivity of body similarity (Diffinitione II). -/
  simBody_refl' : ∀ b, (b, b) ∈ simBodySet
  /-- Symmetry of body similarity (Diffinitione II). -/
  simBody_symm' : ∀ {b₁ b₂}, (b₁, b₂) ∈ simBodySet → (b₂, b₁) ∈ simBodySet
  /-- Transitivity of body similarity (Diffinitione II). -/
  simBody_trans' : ∀ {b₁ b₂ b₃},
    (b₁, b₂) ∈ simBodySet → (b₂, b₃) ∈ simBodySet → (b₁, b₃) ∈ simBodySet
  /-- **Diffinitione IX**: Type of stationary resistants (`resistenti`) capable of receiving a
  percussion or damage from a moving heavy body. -/
  Resistant : Type
  /-- Existence of at least one resistant for testing hypothetical impacts. -/
  resistant_nonempty : Nonempty Resistant
  /-- **Diffinitione X**: Similarity relation (`resistenti simili`) on resistants. -/
  simResSet : Set (Resistant × Resistant)
  /-- Reflexivity of resistant similarity (Diffinitione X). -/
  simRes_refl' : ∀ r, (r, r) ∈ simResSet
  /-- Symmetry of resistant similarity (Diffinitione X). -/
  simRes_symm' : ∀ {r₁ r₂}, (r₁, r₂) ∈ simResSet → (r₂, r₁) ∈ simResSet
  /-- Transitivity of resistant similarity (Diffinitione X). -/
  simRes_trans' : ∀ {r₁ r₂ r₃},
    (r₁, r₂) ∈ simResSet → (r₂, r₃) ∈ simResSet → (r₁, r₃) ∈ simResSet
  /-- **Diffinitione V**: Type of local motions (`movimenti`) of equally heavy bodies from one
  place to another, bounded by a starting instant `0` and terminal instant `length m`. -/
  Motion : Type
  /-- The equally heavy body undergoing a given motion (Diffinitione V). -/
  body : Motion → Body
  /-- Total spatial span (`spacio`) traversed by a motion (Diffinitione V). -/
  length : Motion → ℝ
  /-- Every motion traverses a strictly positive spatial span (Diffinitione V). -/
  length_pos : ∀ m, 0 < length m
  /-- Instantaneous velocity (`velocita`) of a motion at position/instant `s`. -/
  vel : Motion → Instant → ℝ
  /-- **Diffinitione IIII**: Elapsed time (`tempo`) measuring a motion between two instants. -/
  elapsedTime : Motion → Instant → Instant → ℝ
  /-- Zero elapsed time at a single instant (Diffinitione III & IIII). -/
  elapsedTime_self : ∀ m s, elapsedTime m s s = 0
  /-- Additivity of elapsed time across contiguous intervals (Diffinitione IIII). -/
  elapsedTime_add : ∀ m a b c, elapsedTime m a c = elapsedTime m a b + elapsedTime m b c
  /-- Strictly positive elapsed time across any nondegenerate subinterval (Diffinitione IIII). -/
  elapsedTime_pos : ∀ m a b, 0 ≤ a → a < b → b ≤ length m → 0 < elapsedTime m a b
  /-- **Diffinitione XI**: Effect (`effetto`, percussion/damage/hole) produced by a moving body
  at instant/place `s` in a resistant `r`. -/
  effect : Motion → Instant → Resistant → ℝ
  /-- **Diffinitione VI**: Intervals `(a, b)` on which motion `m` proceeds by natural motion
  (`moto naturale`). -/
  naturalIntervals : Motion → Set (Instant × Instant)
  /-- Natural motion intervals lie within `[0, length m]` with `a ≤ b` (Diffinitione VI). -/
  isNaturalOn_bounds' : ∀ {m a b}, (a, b) ∈ naturalIntervals m → 0 ≤ a ∧ a ≤ b ∧ b ≤ length m
  /-- Subintervals of a natural motion are natural (Diffinitione VI). -/
  isNaturalOn_sub' : ∀ {m a b c d},
    (a, b) ∈ naturalIntervals m → a ≤ c → c ≤ d → d ≤ b → (c, d) ∈ naturalIntervals m
  /-- **Diffinitione VII**: Intervals `(a, b)` on which motion `m` proceeds by violent motion
  (`moto violente`). -/
  violentIntervals : Motion → Set (Instant × Instant)
  /-- Violent motion intervals lie within `[0, length m]` with `a ≤ b` (Diffinitione VII). -/
  isViolentOn_bounds' : ∀ {m a b}, (a, b) ∈ violentIntervals m → 0 ≤ a ∧ a ≤ b ∧ b ≤ length m
  /-- Subintervals of a violent motion are violent (Diffinitione VII). -/
  isViolentOn_sub' : ∀ {m a b c d},
    (a, b) ∈ violentIntervals m → a ≤ c → c ≤ d → d ≤ b → (c, d) ∈ violentIntervals m
  /-- **Diffinitione X (equal velocities)**: Similar bodies with equal velocity produce equal
  effects in similar resistants. -/
  simRes_eq_effect' : ∀ {m₁ m₂ s₁ s₂ r₁ r₂},
    (body m₁, body m₂) ∈ simBodySet → (r₁, r₂) ∈ simResSet →
    0 ≤ s₁ → s₁ ≤ length m₁ → 0 ≤ s₂ → s₂ ≤ length m₂ →
    vel m₁ s₁ = vel m₂ s₂ → effect m₁ s₁ r₁ = effect m₂ s₂ r₂
  /-- **Diffinitione X (unequal velocities)**: Among similar bodies and similar resistants, the
  faster body produces the strictly greater effect. -/
  simRes_lt_effect' : ∀ {m₁ m₂ s₁ s₂ r₁ r₂},
    (body m₁, body m₂) ∈ simBodySet → (r₁, r₂) ∈ simResSet →
    0 ≤ s₁ → s₁ ≤ length m₁ → 0 ≤ s₂ → s₂ ≤ length m₂ →
    vel m₁ s₁ < vel m₂ s₂ → effect m₁ s₁ r₁ < effect m₂ s₂ r₂
  /-- **Diffinitione XIII**: Type of moving powers (`possanze moventi`), artificial machines or
  agents capable of projecting an equally heavy body violently through air. -/
  Power : Type
  /-- Violent motion produced by a moving power projecting a heavy body (Diffinitione XIII). -/
  launch : Power → Body → Motion
  /-- The projected motion moves the launched body (Diffinitione XIII). -/
  launch_body : ∀ p b, body (launch p b) = b
  /-- A moving power projects a body in pure violent motion (Diffinitione XIII). -/
  launch_violent' : ∀ p b, (0, length (launch p b)) ∈ violentIntervals (launch p b)
  /-- **Diffinitione XIIII**: Similarity and equality relation (`simile et eguale`) on moving
  powers. -/
  simPowerSet : Set (Power × Power)
  /-- Reflexivity of moving-power similarity (Diffinitione XIIII). -/
  simPower_refl' : ∀ p, (p, p) ∈ simPowerSet
  /-- Symmetry of moving-power similarity (Diffinitione XIIII). -/
  simPower_symm' : ∀ {p₁ p₂}, (p₁, p₂) ∈ simPowerSet → (p₂, p₁) ∈ simPowerSet
  /-- Transitivity of moving-power similarity (Diffinitione XIIII). -/
  simPower_trans' : ∀ {p₁ p₂ p₃},
    (p₁, p₂) ∈ simPowerSet → (p₂, p₃) ∈ simPowerSet → (p₁, p₃) ∈ simPowerSet
  /-- **Diffinitione XIIII**: Similar and equal moving powers projecting similar bodies produce
  equal violent motions (equal spatial span, equal time, equal velocities). -/
  simPower_equalMotion' : ∀ {p₁ p₂ b₁ b₂},
    (p₁, p₂) ∈ simPowerSet → (b₁, b₂) ∈ simBodySet →
    length (launch p₁ b₁) = length (launch p₂ b₂) ∧
    elapsedTime (launch p₁ b₁) 0 (length (launch p₁ b₁)) =
      elapsedTime (launch p₂ b₂) 0 (length (launch p₂ b₂)) ∧
    ∀ δ, 0 ≤ δ → δ ≤ length (launch p₁ b₁) → vel (launch p₁ b₁) δ = vel (launch p₂ b₂) δ
  /-- **Suppositione I**: In any motion, an equally heavy body goes faster where it produces
  a greater effect in a resistant. -/
  supposition_I : ∀ {m s₁ s₂ r},
    0 ≤ s₁ → s₁ ≤ length m → 0 ≤ s₂ → s₂ ≤ length m →
    effect m s₁ r < effect m s₂ r → vel m s₁ < vel m s₂
  /-- **Suppositione II (natural motions)**: Two similar bodies in natural motion across equal
  spatial intervals `[a₁, b₁]` and `[a₂, b₂]` with equal velocity at their starting or ending
  instants traverse those spaces in equal times with equal velocity throughout. -/
  supposition_II_natural' : ∀ {m₁ m₂ a₁ b₁ a₂ b₂},
    (body m₁, body m₂) ∈ simBodySet →
    (a₁, b₁) ∈ naturalIntervals m₁ → (a₂, b₂) ∈ naturalIntervals m₂ →
    b₁ - a₁ = b₂ - a₂ →
    (vel m₁ b₁ = vel m₂ b₂ ∨ vel m₁ a₁ = vel m₂ a₂) →
    elapsedTime m₁ a₁ b₁ = elapsedTime m₂ a₂ b₂ ∧
    ∀ δ, 0 ≤ δ → δ ≤ b₁ - a₁ → vel m₁ (a₁ + δ) = vel m₂ (a₂ + δ)
  /-- **Suppositione II (violent motions)**: Two similar bodies in violent motion across equal
  spatial intervals `[a₁, b₁]` and `[a₂, b₂]` with equal velocity at their starting or ending
  instants traverse those spaces in equal times with equal velocity throughout. -/
  supposition_II_violent' : ∀ {m₁ m₂ a₁ b₁ a₂ b₂},
    (body m₁, body m₂) ∈ simBodySet →
    (a₁, b₁) ∈ violentIntervals m₁ → (a₂, b₂) ∈ violentIntervals m₂ →
    b₁ - a₁ = b₂ - a₂ →
    (vel m₁ b₁ = vel m₂ b₂ ∨ vel m₁ a₁ = vel m₂ a₂) →
    elapsedTime m₁ a₁ b₁ = elapsedTime m₂ a₂ b₂ ∧
    ∀ δ, 0 ≤ δ → δ ≤ b₁ - a₁ → vel m₁ (a₁ + δ) = vel m₂ (a₂ + δ)
  /-- **Suppositione III**: Where similar bodies would make equal effects in similar resistants,
  they pass through those instants/places with equal velocity. -/
  supposition_III' : ∀ {m₁ m₂ s₁ s₂ r₁ r₂},
    (body m₁, body m₂) ∈ simBodySet → (r₁, r₂) ∈ simResSet →
    0 ≤ s₁ → s₁ ≤ length m₁ → 0 ≤ s₂ → s₂ ≤ length m₂ →
    effect m₁ s₁ r₁ = effect m₂ s₂ r₂ → vel m₁ s₁ = vel m₂ s₂
  /-- **Suppositione IIII**: Where similar bodies would make unequal effects in similar
  resistants, the one making the greater effect passes faster. -/
  supposition_IV' : ∀ {m₁ m₂ s₁ s₂ r₁ r₂},
    (body m₁, body m₂) ∈ simBodySet → (r₁, r₂) ∈ simResSet →
    0 ≤ s₁ → s₁ ≤ length m₁ → 0 ≤ s₂ → s₂ ≤ length m₂ →
    effect m₁ s₁ r₁ < effect m₂ s₂ r₂ → vel m₁ s₁ < vel m₂ s₂
  /-- **Suppositione V**: The effects of similar bodies made at the final instants of their pure
  violent motions in similar resistants are equal. -/
  supposition_V' : ∀ {m₁ m₂ r₁ r₂},
    (body m₁, body m₂) ∈ simBodySet → (r₁, r₂) ∈ simResSet →
    (0, length m₁) ∈ violentIntervals m₁ → (0, length m₂) ∈ violentIntervals m₂ →
    effect m₁ (length m₁) r₁ = effect m₂ (length m₂) r₂
  /-- **Comuna sententia I**: The greater the height/distance fallen in natural motion, the
  greater the effect an equally heavy body produces in a resistant. -/
  common_notion_I' : ∀ {m a b s₁ s₂ r},
    (a, b) ∈ naturalIntervals m → a ≤ s₁ → s₁ < s₂ → s₂ ≤ b →
    effect m s₁ r < effect m s₂ r
  /-- **Comuna sententia II**: Similar heavy bodies falling in natural motion from equal heights
  onto similar resistants produce equal effects. -/
  common_notion_II' : ∀ {m₁ m₂ h r₁ r₂},
    (body m₁, body m₂) ∈ simBodySet → (r₁, r₂) ∈ simResSet →
    (0, length m₁) ∈ naturalIntervals m₁ → (0, length m₂) ∈ naturalIntervals m₂ →
    0 ≤ h → h ≤ length m₁ → h ≤ length m₂ →
    effect m₁ h r₁ = effect m₂ h r₂
  /-- **Comuna sententia III**: Similar heavy bodies falling in natural motion from unequal
  heights (relative to the resistants) produce unequal effects, and the one coming from the
  greater height produces the greater effect. -/
  common_notion_III' : ∀ {m₁ m₂ h₁ h₂ r₁ r₂},
    (body m₁, body m₂) ∈ simBodySet → (r₁, r₂) ∈ simResSet →
    (0, length m₁) ∈ naturalIntervals m₁ → (0, length m₂) ∈ naturalIntervals m₂ →
    0 ≤ h₂ → h₂ < h₁ → h₁ ≤ length m₁ → h₂ ≤ length m₂ →
    effect m₂ h₂ r₂ < effect m₁ h₁ r₁
  /-- **Comuna sententia IV**: In violent motion, the closer a resistant is to the beginning of
  the motion, the greater the effect the heavy body makes in it. -/
  common_notion_IV' : ∀ {m a b s₁ s₂ r},
    (a, b) ∈ violentIntervals m → a ≤ s₁ → s₁ < s₂ → s₂ ≤ b →
    effect m s₂ r < effect m s₁ r

namespace TartagliaSystem

variable (S : TartagliaSystem)

/-! ### Predicate Wrappers and Axiom Accessors -/

/-- **Diffinitione II**: Similarity and equality of equally heavy bodies (`simili et eguali`). -/
@[expose] def simBody (b₁ b₂ : S.Body) : Prop := (b₁, b₂) ∈ S.simBodySet

lemma simBody_refl (b : S.Body) : S.simBody b b := S.simBody_refl' b

lemma simBody_symm {b₁ b₂ : S.Body} (h : S.simBody b₁ b₂) : S.simBody b₂ b₁ :=
  S.simBody_symm' h

lemma simBody_trans {b₁ b₂ b₃ : S.Body} (h₁ : S.simBody b₁ b₂) (h₂ : S.simBody b₂ b₃) :
    S.simBody b₁ b₃ :=
  S.simBody_trans' h₁ h₂

/-- **Diffinitione X**: Similarity of resistants (`resistenti simili`). -/
@[expose] def simRes (r₁ r₂ : S.Resistant) : Prop := (r₁, r₂) ∈ S.simResSet

lemma simRes_refl (r : S.Resistant) : S.simRes r r := S.simRes_refl' r

lemma simRes_symm {r₁ r₂ : S.Resistant} (h : S.simRes r₁ r₂) : S.simRes r₂ r₁ :=
  S.simRes_symm' h

lemma simRes_trans {r₁ r₂ r₃ : S.Resistant} (h₁ : S.simRes r₁ r₂) (h₂ : S.simRes r₂ r₃) :
    S.simRes r₁ r₃ :=
  S.simRes_trans' h₁ h₂

/-- **Diffinitione VI**: Predicate that motion `m` proceeds by natural motion (`moto naturale`)
across `[a, b]`. -/
@[expose] def isNaturalOn (m : S.Motion) (a b : Instant) : Prop := (a, b) ∈ S.naturalIntervals m

lemma isNaturalOn_bounds {m : S.Motion} {a b : Instant} (h : S.isNaturalOn m a b) :
    0 ≤ a ∧ a ≤ b ∧ b ≤ S.length m :=
  S.isNaturalOn_bounds' h

lemma isNaturalOn_sub {m : S.Motion} {a b c d : Instant} (h : S.isNaturalOn m a b)
    (hac : a ≤ c) (hcd : c ≤ d) (hdb : d ≤ b) : S.isNaturalOn m c d :=
  S.isNaturalOn_sub' h hac hcd hdb

/-- **Diffinitione VII**: Predicate that motion `m` proceeds by violent motion (`moto violente`)
across `[a, b]`. -/
@[expose] def isViolentOn (m : S.Motion) (a b : Instant) : Prop := (a, b) ∈ S.violentIntervals m

lemma isViolentOn_bounds {m : S.Motion} {a b : Instant} (h : S.isViolentOn m a b) :
    0 ≤ a ∧ a ≤ b ∧ b ≤ S.length m :=
  S.isViolentOn_bounds' h

lemma isViolentOn_sub {m : S.Motion} {a b c d : Instant} (h : S.isViolentOn m a b)
    (hac : a ≤ c) (hcd : c ≤ d) (hdb : d ≤ b) : S.isViolentOn m c d :=
  S.isViolentOn_sub' h hac hcd hdb

lemma simRes_eq_effect {m₁ m₂ : S.Motion} {s₁ s₂ : Instant} {r₁ r₂ : S.Resistant}
    (hb : S.simBody (S.body m₁) (S.body m₂)) (hr : S.simRes r₁ r₂)
    (hs₁0 : 0 ≤ s₁) (hs₁L : s₁ ≤ S.length m₁) (hs₂0 : 0 ≤ s₂) (hs₂L : s₂ ≤ S.length m₂)
    (hv : S.vel m₁ s₁ = S.vel m₂ s₂) : S.effect m₁ s₁ r₁ = S.effect m₂ s₂ r₂ :=
  S.simRes_eq_effect' hb hr hs₁0 hs₁L hs₂0 hs₂L hv

lemma simRes_lt_effect {m₁ m₂ : S.Motion} {s₁ s₂ : Instant} {r₁ r₂ : S.Resistant}
    (hb : S.simBody (S.body m₁) (S.body m₂)) (hr : S.simRes r₁ r₂)
    (hs₁0 : 0 ≤ s₁) (hs₁L : s₁ ≤ S.length m₁) (hs₂0 : 0 ≤ s₂) (hs₂L : s₂ ≤ S.length m₂)
    (hv : S.vel m₁ s₁ < S.vel m₂ s₂) : S.effect m₁ s₁ r₁ < S.effect m₂ s₂ r₂ :=
  S.simRes_lt_effect' hb hr hs₁0 hs₁L hs₂0 hs₂L hv

lemma launch_violent (p : S.Power) (b : S.Body) :
    S.isViolentOn (S.launch p b) 0 (S.length (S.launch p b)) :=
  S.launch_violent' p b

/-- **Diffinitione XIIII**: Similarity and equality of moving powers (`simile et eguale`). -/
@[expose] def simPower (p₁ p₂ : S.Power) : Prop := (p₁, p₂) ∈ S.simPowerSet

lemma simPower_refl (p : S.Power) : S.simPower p p := S.simPower_refl' p

lemma simPower_symm {p₁ p₂ : S.Power} (h : S.simPower p₁ p₂) : S.simPower p₂ p₁ :=
  S.simPower_symm' h

lemma simPower_trans {p₁ p₂ p₃ : S.Power} (h₁ : S.simPower p₁ p₂) (h₂ : S.simPower p₂ p₃) :
    S.simPower p₁ p₃ :=
  S.simPower_trans' h₁ h₂

lemma simPower_equalMotion {p₁ p₂ : S.Power} {b₁ b₂ : S.Body}
    (hp : S.simPower p₁ p₂) (hb : S.simBody b₁ b₂) :
    S.length (S.launch p₁ b₁) = S.length (S.launch p₂ b₂) ∧
    S.elapsedTime (S.launch p₁ b₁) 0 (S.length (S.launch p₁ b₁)) =
      S.elapsedTime (S.launch p₂ b₂) 0 (S.length (S.launch p₂ b₂)) ∧
    ∀ δ, 0 ≤ δ → δ ≤ S.length (S.launch p₁ b₁) →
      S.vel (S.launch p₁ b₁) δ = S.vel (S.launch p₂ b₂) δ :=
  S.simPower_equalMotion' hp hb

lemma supposition_II_natural {m₁ m₂ : S.Motion} {a₁ b₁ a₂ b₂ : Instant}
    (hb : S.simBody (S.body m₁) (S.body m₂))
    (h₁ : S.isNaturalOn m₁ a₁ b₁) (h₂ : S.isNaturalOn m₂ a₂ b₂)
    (hlen : b₁ - a₁ = b₂ - a₂)
    (hv : S.vel m₁ b₁ = S.vel m₂ b₂ ∨ S.vel m₁ a₁ = S.vel m₂ a₂) :
    S.elapsedTime m₁ a₁ b₁ = S.elapsedTime m₂ a₂ b₂ ∧
    ∀ δ, 0 ≤ δ → δ ≤ b₁ - a₁ → S.vel m₁ (a₁ + δ) = S.vel m₂ (a₂ + δ) :=
  S.supposition_II_natural' hb h₁ h₂ hlen hv

lemma supposition_II_violent {m₁ m₂ : S.Motion} {a₁ b₁ a₂ b₂ : Instant}
    (hb : S.simBody (S.body m₁) (S.body m₂))
    (h₁ : S.isViolentOn m₁ a₁ b₁) (h₂ : S.isViolentOn m₂ a₂ b₂)
    (hlen : b₁ - a₁ = b₂ - a₂)
    (hv : S.vel m₁ b₁ = S.vel m₂ b₂ ∨ S.vel m₁ a₁ = S.vel m₂ a₂) :
    S.elapsedTime m₁ a₁ b₁ = S.elapsedTime m₂ a₂ b₂ ∧
    ∀ δ, 0 ≤ δ → δ ≤ b₁ - a₁ → S.vel m₁ (a₁ + δ) = S.vel m₂ (a₂ + δ) :=
  S.supposition_II_violent' hb h₁ h₂ hlen hv

lemma supposition_III {m₁ m₂ : S.Motion} {s₁ s₂ : Instant} {r₁ r₂ : S.Resistant}
    (hb : S.simBody (S.body m₁) (S.body m₂)) (hr : S.simRes r₁ r₂)
    (hs₁0 : 0 ≤ s₁) (hs₁L : s₁ ≤ S.length m₁) (hs₂0 : 0 ≤ s₂) (hs₂L : s₂ ≤ S.length m₂)
    (heff : S.effect m₁ s₁ r₁ = S.effect m₂ s₂ r₂) : S.vel m₁ s₁ = S.vel m₂ s₂ :=
  S.supposition_III' hb hr hs₁0 hs₁L hs₂0 hs₂L heff

lemma supposition_IV {m₁ m₂ : S.Motion} {s₁ s₂ : Instant} {r₁ r₂ : S.Resistant}
    (hb : S.simBody (S.body m₁) (S.body m₂)) (hr : S.simRes r₁ r₂)
    (hs₁0 : 0 ≤ s₁) (hs₁L : s₁ ≤ S.length m₁) (hs₂0 : 0 ≤ s₂) (hs₂L : s₂ ≤ S.length m₂)
    (heff : S.effect m₁ s₁ r₁ < S.effect m₂ s₂ r₂) : S.vel m₁ s₁ < S.vel m₂ s₂ :=
  S.supposition_IV' hb hr hs₁0 hs₁L hs₂0 hs₂L heff

lemma supposition_V {m₁ m₂ : S.Motion} {r₁ r₂ : S.Resistant}
    (hb : S.simBody (S.body m₁) (S.body m₂)) (hr : S.simRes r₁ r₂)
    (h₁ : S.isViolentOn m₁ 0 (S.length m₁)) (h₂ : S.isViolentOn m₂ 0 (S.length m₂)) :
    S.effect m₁ (S.length m₁) r₁ = S.effect m₂ (S.length m₂) r₂ :=
  S.supposition_V' hb hr h₁ h₂

lemma common_notion_I {m : S.Motion} {a b s₁ s₂ : Instant} {r : S.Resistant}
    (hnat : S.isNaturalOn m a b) (hs₁ : a ≤ s₁) (hlt : s₁ < s₂) (hs₂ : s₂ ≤ b) :
    S.effect m s₁ r < S.effect m s₂ r :=
  S.common_notion_I' hnat hs₁ hlt hs₂

lemma common_notion_II {m₁ m₂ : S.Motion} {h : Instant} {r₁ r₂ : S.Resistant}
    (hb : S.simBody (S.body m₁) (S.body m₂)) (hr : S.simRes r₁ r₂)
    (h₁ : S.isNaturalOn m₁ 0 (S.length m₁)) (h₂ : S.isNaturalOn m₂ 0 (S.length m₂))
    (hh0 : 0 ≤ h) (hh₁ : h ≤ S.length m₁) (hh₂ : h ≤ S.length m₂) :
    S.effect m₁ h r₁ = S.effect m₂ h r₂ :=
  S.common_notion_II' hb hr h₁ h₂ hh0 hh₁ hh₂

lemma common_notion_III {m₁ m₂ : S.Motion} {h₁ h₂ : Instant} {r₁ r₂ : S.Resistant}
    (hb : S.simBody (S.body m₁) (S.body m₂)) (hr : S.simRes r₁ r₂)
    (hn₁ : S.isNaturalOn m₁ 0 (S.length m₁)) (hn₂ : S.isNaturalOn m₂ 0 (S.length m₂))
    (hh₂0 : 0 ≤ h₂) (hlt : h₂ < h₁) (hh₁L : h₁ ≤ S.length m₁) (hh₂L : h₂ ≤ S.length m₂) :
    S.effect m₂ h₂ r₂ < S.effect m₁ h₁ r₁ :=
  S.common_notion_III' hb hr hn₁ hn₂ hh₂0 hlt hh₁L hh₂L

lemma common_notion_IV {m : S.Motion} {a b s₁ s₂ : Instant} {r : S.Resistant}
    (hviol : S.isViolentOn m a b) (hs₁ : a ≤ s₁) (hlt : s₁ < s₂) (hs₂ : s₂ ≤ b) :
    S.effect m s₂ r < S.effect m s₁ r :=
  S.common_notion_IV' hviol hs₁ hlt hs₂

/-! ### Derived Definitions (Diffinitioni VI–XIIII) -/

/-- **Diffinitione VI**: A pure natural motion (`moto naturale`) over its full span
`[0, length m]`. -/
@[expose] def isPureNatural (m : S.Motion) : Prop :=
  S.isNaturalOn m 0 (S.length m)

/-- **Diffinitione VII**: A pure violent motion (`moto violente`) over its full span
`[0, length m]`. -/
@[expose] def isPureViolent (m : S.Motion) : Prop :=
  S.isViolentOn m 0 (S.length m)

/-- **Diffinitione VIII**: Two motions are equal on subintervals `[a₁, b₁]` and `[a₂, b₂]`
(`movimenti eguali`) when the bodies are similar and traverse equal intervals in equal times
with equal velocity throughout. -/
@[expose] def EqualMotionOn (m₁ m₂ : S.Motion) (a₁ b₁ a₂ b₂ : Instant) : Prop :=
  S.simBody (S.body m₁) (S.body m₂) ∧
  b₁ - a₁ = b₂ - a₂ ∧
  S.elapsedTime m₁ a₁ b₁ = S.elapsedTime m₂ a₂ b₂ ∧
  ∀ δ : ℝ, 0 ≤ δ → δ ≤ b₁ - a₁ → S.vel m₁ (a₁ + δ) = S.vel m₂ (a₂ + δ)

/-- **Diffinitione VIII**: Two complete motions are equal (`movimenti eguali`). -/
@[expose] def EqualMotion (m₁ m₂ : S.Motion) : Prop :=
  S.EqualMotionOn m₁ m₂ 0 (S.length m₁) 0 (S.length m₂)

/-- **Diffinitione XII**: Equal effects (`effetti eguali`) of two moving bodies on resistants. -/
@[expose] def EqualEffect (m₁ : S.Motion) (s₁ : Instant) (r₁ : S.Resistant)
    (m₂ : S.Motion) (s₂ : Instant) (r₂ : S.Resistant) : Prop :=
  S.effect m₁ s₁ r₁ = S.effect m₂ s₂ r₂

/-- **Diffinitione XII**: Unequal effects (`ineguali effetti`) of two moving bodies on
resistants. -/
@[expose] def UnequalEffect (m₁ : S.Motion) (s₁ : Instant) (r₁ : S.Resistant)
    (m₂ : S.Motion) (s₂ : Instant) (r₂ : S.Resistant) : Prop :=
  S.effect m₁ s₁ r₁ ≠ S.effect m₂ s₂ r₂

/-- **Diffinitione XIIII**: Dissimilar and unequal moving powers (`dissimile et ineguale`). -/
@[expose] def DissimilarPower (p₁ p₂ : S.Power) : Prop :=
  ¬ S.simPower p₁ p₂

/-- A compound violent-then-natural trajectory (`Propositione V` and `Propositione VI`),
proceeding purely by violent motion on `[0, d]` and purely by natural motion on `[d, length m]`,
separated by the transition instant `d`. -/
@[expose] def isCompoundMotion (m : S.Motion) (d : Instant) : Prop :=
  0 < d ∧ d < S.length m ∧ S.isViolentOn m 0 d ∧ S.isNaturalOn m d (S.length m)

/-! ### Immediate Consequences of Definitions and Suppositions -/

/-- Wrapper linking `Suppositione II` (natural motions) to `EqualMotionOn` (Diffinitione VIII). -/
lemma supposition_II_natural_equalMotion (m1 : S.Motion) (m2 : S.Motion)
    (a1 : Instant) (b1 : Instant) (a2 : Instant) (b2 : Instant)
    (hb : S.simBody (S.body m1) (S.body m2))
    (h1 : S.isNaturalOn m1 a1 b1) (h2 : S.isNaturalOn m2 a2 b2)
    (hlen : b1 - a1 = b2 - a2)
    (hv : S.vel m1 b1 = S.vel m2 b2 ∨ S.vel m1 a1 = S.vel m2 a2) :
    S.EqualMotionOn m1 m2 a1 b1 a2 b2 := by
  obtain ⟨ht, hvel⟩ := S.supposition_II_natural hb h1 h2 hlen hv
  exact ⟨hb, hlen, ht, hvel⟩

/-- Wrapper linking `Suppositione II` (violent motions) to `EqualMotionOn` (Diffinitione VIII). -/
lemma supposition_II_violent_equalMotion (m1 : S.Motion) (m2 : S.Motion)
    (a1 : Instant) (b1 : Instant) (a2 : Instant) (b2 : Instant)
    (hb : S.simBody (S.body m1) (S.body m2))
    (h1 : S.isViolentOn m1 a1 b1) (h2 : S.isViolentOn m2 a2 b2)
    (hlen : b1 - a1 = b2 - a2)
    (hv : S.vel m1 b1 = S.vel m2 b2 ∨ S.vel m1 a1 = S.vel m2 a2) :
    S.EqualMotionOn m1 m2 a1 b1 a2 b2 := by
  obtain ⟨ht, hvel⟩ := S.supposition_II_violent hb h1 h2 hlen hv
  exact ⟨hb, hlen, ht, hvel⟩

/-- **Suppositione IIII (inequality form)**: Where similar bodies would make unequal effects in
similar resistants, they pass with unequal velocities. -/
lemma supposition_IV_ne (m1 : S.Motion) (m2 : S.Motion) (s1 : Instant) (s2 : Instant)
    {r1 r2 : S.Resistant}
    (hb : S.simBody (S.body m1) (S.body m2)) (hr : S.simRes r1 r2)
    (hs10 : 0 ≤ s1) (hs1L : s1 ≤ S.length m1) (hs20 : 0 ≤ s2) (hs2L : s2 ≤ S.length m2)
    (hne : S.UnequalEffect m1 s1 r1 m2 s2 r2) :
    S.vel m1 s1 ≠ S.vel m2 s2 := by
  rcases lt_or_gt_of_ne hne with h | h
  · exact ne_of_lt (S.supposition_IV hb hr hs10 hs1L hs20 hs2L h)
  · exact ne_of_gt (S.supposition_IV (S.simBody_symm hb) (S.simRes_symm hr) hs20 hs2L hs10 hs1L h)

/-- **Diffinitione XIIII (EqualMotion form)**: Similar moving powers projecting similar bodies
produce equal violent motions. -/
lemma simPower_equalMotion_launch (p1 : S.Power) (p2 : S.Power) (b1 : S.Body) (b2 : S.Body)
    (hp : S.simPower p1 p2) (hb : S.simBody b1 b2) :
    S.EqualMotion (S.launch p1 b1) (S.launch p2 b2) := by
  obtain ⟨hlen, ht, hvel⟩ := S.simPower_equalMotion hp hb
  refine ⟨?_, ?_, ht, ?_⟩
  · rw [S.launch_body, S.launch_body]
    exact hb
  · simp [hlen]
  · intro δ hδ0 hδL
    simp only [zero_add, sub_zero] at hδL ⊢
    exact hvel δ hδ0 hδL

/-! ### Propositione I and its Corollaries -/

/-- **Propositione I**: Every equally heavy body in natural motion goes faster the farther it
moves from its beginning. (In the accompanying scholium Tartaglia also observes that a body
dropped through a diametral tunnel piercing the Earth would overshoot the center by violent
motion and return by natural motion in damped oscillation, concluding that natural motion
causes violent motion, not conversely.) -/
theorem proposition_I (m : S.Motion) {a b : Instant} (s1 : Instant) (s2 : Instant)
    (hnat : S.isNaturalOn m a b) (hs1 : a ≤ s1) (hlt : s1 < s2) (hs2 : s2 ≤ b) :
    S.vel m s1 < S.vel m s2 := by
  obtain ⟨r⟩ := S.resistant_nonempty
  obtain ⟨ha0, -, hbL⟩ := S.isNaturalOn_bounds hnat
  exact S.supposition_I (by linarith) (by linarith) (by linarith) (by linarith)
    (S.common_notion_I (r := r) hnat hs1 hlt hs2)

/-- **Propositione I (StrictMonoOn form)**: Velocity is strictly increasing on any natural
motion interval `[a, b]`. -/
lemma proposition_I_strictMonoOn (m : S.Motion) (a : Instant) (b : Instant)
    (hnat : S.isNaturalOn m a b) :
    StrictMonoOn (S.vel m) (TimeInterval a b) := by
  intro s1 hs1 s2 hs2 hlt
  exact S.proposition_I m s1 s2 hnat hs1.1 hlt hs2.2

/-- **Propositione I (approaching the end)**: In natural motion, the closer the body gets to
its terminal instant `b`, the faster it moves. -/
lemma proposition_I_near_end (m : S.Motion) {a b : Instant} (s1 : Instant) (s2 : Instant)
    (hnat : S.isNaturalOn m a b)
    (hs1a : a ≤ s1) (_hs1b : s1 ≤ b) (_hs2a : a ≤ s2) (hs2b : s2 ≤ b)
    (hnear : b - s2 < b - s1) :
    S.vel m s1 < S.vel m s2 := by
  exact S.proposition_I m s1 s2 hnat hs1a (by linarith) hs2b

/-- **Propositione I, Correlario Primo (beginning)**: An equally heavy body goes strictly
slowest at the beginning of natural motion than at any later place. -/
lemma proposition_I_cor_1_start (m : S.Motion) (a : Instant) {b : Instant} (s : Instant)
    (hnat : S.isNaturalOn m a b) (hsa : a < s) (hsb : s ≤ b) :
    S.vel m a < S.vel m s := by
  exact S.proposition_I m a s hnat le_rfl hsa hsb

/-- **Propositione I, Correlario Primo (end)**: An equally heavy body goes strictly fastest at
the end of natural motion than at any earlier place. -/
lemma proposition_I_cor_1_end (m : S.Motion) {a : Instant} (b : Instant) (s : Instant)
    (hnat : S.isNaturalOn m a b) (hsa : a ≤ s) (hsb : s < b) :
    S.vel m s < S.vel m b := S.proposition_I m s b hnat hsa hsb le_rfl

/-- **Propositione I, Correlario Primo (longer space)**: The longer the space passed through in
natural motion (comparing similar bodies), the faster the body goes at the end. -/
lemma proposition_I_cor_1_longer (m1 : S.Motion) (m2 : S.Motion)
    (hb : S.simBody (S.body m1) (S.body m2))
    (h1 : S.isPureNatural m1) (h2 : S.isPureNatural m2)
    (hlen : S.length m2 < S.length m1) :
    S.vel m2 (S.length m2) < S.vel m1 (S.length m1) := by
  obtain ⟨r⟩ := S.resistant_nonempty
  have heff : S.effect m2 (S.length m2) r < S.effect m1 (S.length m1) r :=
    S.common_notion_III hb (S.simRes_refl r) h1 h2
      (le_of_lt (S.length_pos m2)) hlen le_rfl le_rfl
  exact S.supposition_IV (S.simBody_symm hb) (S.simRes_refl r)
    (le_of_lt (S.length_pos m2)) le_rfl (le_of_lt (S.length_pos m1)) le_rfl heff

/-- **Propositione I, Correlario Primo**: In any pure natural motion, the body moves slowest at
the beginning and fastest at the end; and the longer the space traversed, the faster the final
velocity. -/
theorem proposition_I_cor_1 (m : S.Motion) (hnat : S.isPureNatural m) :
    (∀ s, 0 < s → s ≤ S.length m → S.vel m 0 < S.vel m s) ∧
    (∀ s, 0 ≤ s → s < S.length m → S.vel m s < S.vel m (S.length m)) ∧
    (∀ m', S.simBody (S.body m) (S.body m') → S.isPureNatural m' →
      S.length m < S.length m' → S.vel m (S.length m) < S.vel m' (S.length m')) := by
  refine ⟨fun s h0 hL => S.proposition_I_cor_1_start m 0 s hnat h0 hL,
    fun s h0 hL => S.proposition_I_cor_1_end m (S.length m) s hnat h0 hL,
    fun m' hb hnat' hlen => S.proposition_I_cor_1_longer m' m (S.simBody_symm hb) hnat' hnat hlen⟩

/-- **Propositione I, Correlario II**: An equally heavy body in natural motion cannot pass
through two distinct instants with equal velocity. -/
theorem proposition_I_cor_2 (m : S.Motion) {a b : Instant} (s1 : Instant) (s2 : Instant)
    (hnat : S.isNaturalOn m a b)
    (hs1a : a ≤ s1) (hs1b : s1 ≤ b) (hs2a : a ≤ s2) (hs2b : s2 ≤ b)
    (hne : s1 ≠ s2) :
    S.vel m s1 ≠ S.vel m s2 := by
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact ne_of_lt (S.proposition_I m s1 s2 hnat hs1a hlt hs2b)
  · exact ne_of_gt (S.proposition_I m s2 s1 hnat hs2a hgt hs1b)

/-- **Propositione I, Correlario II (injectivity form)**: Velocity is injective on any natural
motion interval `[a, b]`. -/
lemma proposition_I_cor_2_injOn (m : S.Motion) (a : Instant) (b : Instant)
    (hnat : S.isNaturalOn m a b) :
    Set.InjOn (S.vel m) (TimeInterval a b) := by
  intro s1 hs1 s2 hs2 hv
  by_contra hne
  exact S.proposition_I_cor_2 m s1 s2 hnat hs1.1 hs1.2 hs2.1 hs2.2 hne hv

/-! ### Propositione II -/

/-- **Propositione II (first part)**: All similar and equal heavy bodies depart from the
beginning of their natural motions with equal velocity (and traverse equal initial spaces in
equal times). -/
lemma proposition_II_part1 (m1 : S.Motion) (m2 : S.Motion)
    (hb : S.simBody (S.body m1) (S.body m2))
    (h1 : S.isPureNatural m1) (h2 : S.isPureNatural m2) :
    S.vel m1 0 = S.vel m2 0 := by
  obtain ⟨r⟩ := S.resistant_nonempty
  set δ := min (S.length m1) (S.length m2)
  have hδ_pos : 0 < δ := lt_min (S.length_pos m1) (S.length_pos m2)
  have hδ_le1 : δ ≤ S.length m1 := min_le_left _ _
  have hδ_le2 : δ ≤ S.length m2 := min_le_right _ _
  have heff : S.effect m1 δ r = S.effect m2 δ r :=
    S.common_notion_II hb (S.simRes_refl r) h1 h2 hδ_pos.le hδ_le1 hδ_le2
  have hvel_δ : S.vel m1 δ = S.vel m2 δ :=
    S.supposition_III hb (S.simRes_refl r) hδ_pos.le hδ_le1 hδ_pos.le hδ_le2 heff
  have hnat1 : S.isNaturalOn m1 0 δ := S.isNaturalOn_sub h1 le_rfl hδ_pos.le hδ_le1
  have hnat2 : S.isNaturalOn m2 0 δ := S.isNaturalOn_sub h2 le_rfl hδ_pos.le hδ_le2
  have ⟨_, hvel⟩ := S.supposition_II_natural hb hnat1 hnat2 rfl (Or.inl hvel_δ)
  simpa using hvel 0 le_rfl (by linarith)

/-- **Propositione II (second part, first proof)**: Arriving at the end of their natural
motions, the similar body that has passed through the longer space moves faster (proved via
Common Notion III and Supposition IIII). -/
lemma proposition_II_part2 (m1 : S.Motion) (m2 : S.Motion)
    (hb : S.simBody (S.body m1) (S.body m2))
    (h1 : S.isPureNatural m1) (h2 : S.isPureNatural m2)
    (hlen : S.length m2 < S.length m1) :
    S.vel m2 (S.length m2) < S.vel m1 (S.length m1) := by
  exact S.proposition_I_cor_1_longer m1 m2 hb h1 h2 hlen

/-- **Propositione II (second part, second proof via Euclid I.3 segment cutting)**: Cutting
from the longer natural transit `[0, length m1]` the initial segment `[0, length m2]` equal to
the shorter transit, the two bodies traverse `[0, length m2]` in equal times with equal
velocity (by Prop. II part 1 and Supposition II), and by Prop. I the first body accelerates
further over `[length m2, length m1]`. -/
theorem proposition_II_part2_euclid (m1 : S.Motion) (m2 : S.Motion)
    (hb : S.simBody (S.body m1) (S.body m2))
    (h1 : S.isPureNatural m1) (h2 : S.isPureNatural m2)
    (hlen : S.length m2 < S.length m1) :
    S.EqualMotionOn m1 m2 0 (S.length m2) 0 (S.length m2) ∧
    S.vel m2 (S.length m2) < S.vel m1 (S.length m1) := by
  have hv0 : S.vel m1 0 = S.vel m2 0 := S.proposition_II_part1 m1 m2 hb h1 h2
  have h1_sub : S.isNaturalOn m1 0 (S.length m2) :=
    S.isNaturalOn_sub h1 le_rfl (S.length_pos m2).le hlen.le
  have heq : S.EqualMotionOn m1 m2 0 (S.length m2) 0 (S.length m2) :=
    S.supposition_II_natural_equalMotion m1 m2 0 (S.length m2) 0 (S.length m2)
      hb h1_sub h2 rfl (Or.inr hv0)
  have hv_end : S.vel m1 (S.length m2) = S.vel m2 (S.length m2) := by
    simpa only [zero_add] using heq.2.2.2 (S.length m2) (S.length_pos m2).le (by linarith)
  refine ⟨heq, ?_⟩
  rw [← hv_end]
  exact S.proposition_I m1 (S.length m2) (S.length m1) h1 (S.length_pos m2).le hlen le_rfl

/-- **Propositione II**: All similar and equal heavy bodies depart from the beginning of their
natural motions with equal velocity, but arriving at the end of their motions, the one that has
passed through a longer space goes faster. -/
theorem proposition_II (m1 : S.Motion) (m2 : S.Motion)
    (hb : S.simBody (S.body m1) (S.body m2))
    (h1 : S.isPureNatural m1) (h2 : S.isPureNatural m2) :
    S.vel m1 0 = S.vel m2 0 ∧
    (S.length m2 < S.length m1 → S.vel m2 (S.length m2) < S.vel m1 (S.length m1)) :=
  ⟨S.proposition_II_part1 m1 m2 hb h1 h2, S.proposition_II_part2 m1 m2 hb h1 h2⟩

/-! ### Propositione III and Propositione IV (with Corollaries of Propositione III) -/

/-- **Propositione III**: The farther an equally heavy body moves from its beginning in violent
motion, the slower it goes. -/
theorem proposition_III (m : S.Motion) {a b : Instant} (s1 : Instant) (s2 : Instant)
    (hviol : S.isViolentOn m a b) (hs1 : a ≤ s1) (hlt : s1 < s2) (hs2 : s2 ≤ b) :
    S.vel m s2 < S.vel m s1 := by
  obtain ⟨r⟩ := S.resistant_nonempty
  obtain ⟨ha0, _, hbL⟩ := S.isViolentOn_bounds hviol
  have heff : S.effect m s2 r < S.effect m s1 r := S.common_notion_IV hviol hs1 hlt hs2
  exact S.supposition_I (by linarith) (by linarith) (by linarith) (by linarith) heff

/-- **Propositione III (StrictAntiOn form)**: Velocity is strictly decreasing on any violent
motion interval `[a, b]`. -/
lemma proposition_III_strictAntiOn (m : S.Motion) (a : Instant) (b : Instant)
    (hviol : S.isViolentOn m a b) :
    StrictAntiOn (S.vel m) (TimeInterval a b) := by
  intro s1 hs1 s2 hs2 hlt
  exact S.proposition_III m s1 s2 hviol hs1.1 hlt hs2.2

/-- **Propositione III (approaching the end)**: In violent motion, the closer the body gets to
its terminal instant `b`, the slower it moves. -/
lemma proposition_III_near_end (m : S.Motion) {a b : Instant} (s1 : Instant) (s2 : Instant)
    (hviol : S.isViolentOn m a b)
    (hs1a : a ≤ s1) (_hs1b : s1 ≤ b) (_hs2a : a ≤ s2) (hs2b : s2 ≤ b)
    (hnear : b - s2 < b - s1) :
    S.vel m s2 < S.vel m s1 := by
  exact S.proposition_III m s1 s2 hviol hs1a (by linarith) hs2b

/-- **Propositione III, Correlario Primo (beginning)**: An equally heavy body goes strictly
fastest at the beginning of every violent motion than at any later place. -/
lemma proposition_III_cor_1_start (m : S.Motion) (a : Instant) {b : Instant} (s : Instant)
    (hviol : S.isViolentOn m a b) (hsa : a < s) (hsb : s ≤ b) :
    S.vel m s < S.vel m a := S.proposition_III m a s hviol le_rfl hsa hsb

/-- **Propositione III, Correlario Primo (end)**: An equally heavy body goes strictly slowest
at the end of every violent motion than at any earlier place. -/
lemma proposition_III_cor_1_end (m : S.Motion) {a : Instant} (b : Instant) (s : Instant)
    (hviol : S.isViolentOn m a b) (hsa : a ≤ s) (hsb : s < b) :
    S.vel m b < S.vel m s := S.proposition_III m s b hviol hsa hsb le_rfl

/-- **Propositione III, Correlario II**: An equally heavy body in violent motion cannot pass
through two distinct instants with equal velocity. -/
theorem proposition_III_cor_2 (m : S.Motion) {a b : Instant} (s1 : Instant) (s2 : Instant)
    (hviol : S.isViolentOn m a b)
    (hs1a : a ≤ s1) (hs1b : s1 ≤ b) (hs2a : a ≤ s2) (hs2b : s2 ≤ b)
    (hne : s1 ≠ s2) :
    S.vel m s1 ≠ S.vel m s2 := by
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact ne_of_gt (S.proposition_III m s1 s2 hviol hs1a hlt hs2b)
  · exact ne_of_lt (S.proposition_III m s2 s1 hviol hs2a hgt hs1b)

/-- **Propositione III, Correlario II (injectivity form)**: Velocity is injective on any
violent motion interval `[a, b]`. -/
lemma proposition_III_cor_2_injOn (m : S.Motion) (a : Instant) (b : Instant)
    (hviol : S.isViolentOn m a b) :
    Set.InjOn (S.vel m) (TimeInterval a b) := by
  intro s1 hs1 s2 hs2 heq
  by_contra hne
  exact S.proposition_III_cor_2 m s1 s2 hviol hs1.1 hs1.2 hs2.1 hs2.2 hne heq

/-- **Propositione IV (first part)**: All similar and equal heavy bodies arriving at the end
of their violent motions move with equal velocity. -/
lemma proposition_IV_part1 (m1 : S.Motion) (m2 : S.Motion)
    (hb : S.simBody (S.body m1) (S.body m2))
    (h1 : S.isPureViolent m1) (h2 : S.isPureViolent m2) :
    S.vel m1 (S.length m1) = S.vel m2 (S.length m2) := by
  obtain ⟨r⟩ := S.resistant_nonempty
  have h1_le : 0 ≤ S.length m1 := le_of_lt (S.length_pos m1)
  have h2_le : 0 ≤ S.length m2 := le_of_lt (S.length_pos m2)
  have heq : S.effect m1 (S.length m1) r = S.effect m2 (S.length m2) r :=
    S.supposition_V hb (S.simRes_refl r) h1 h2
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · exact ne_of_lt (S.simRes_lt_effect hb (S.simRes_refl r) h1_le le_rfl h2_le le_rfl hlt) heq
  · exact ne_of_gt
      (S.simRes_lt_effect (S.simBody_symm hb) (S.simRes_refl r)
        h2_le le_rfl h1_le le_rfl hlt) heq

/-- **Propositione IV (intermediate segment comparison)**: Cutting off from the longer violent
transit `[0, L₁]` the terminal segment `[L₁ - L₂, L₁]` equal to `[0, L₂]`, the two bodies
traverse those terminal segments in equal times with equal velocities, and the first body moves
strictly faster at every point of `[0, L₁ - L₂)` than the second body moves anywhere in
`[0, L₂]`. -/
lemma proposition_IV_initial_segment_faster (m1 : S.Motion) (m2 : S.Motion)
    (hb : S.simBody (S.body m1) (S.body m2))
    (h1 : S.isPureViolent m1) (h2 : S.isPureViolent m2)
    (hlen : S.length m2 < S.length m1) :
    S.EqualMotionOn m1 m2 (S.length m1 - S.length m2) (S.length m1) 0 (S.length m2) ∧
    ∀ s t, 0 ≤ s → s < S.length m1 - S.length m2 → 0 ≤ t → t ≤ S.length m2 →
      S.vel m2 t < S.vel m1 s := by
  have hL2 : 0 < S.length m2 := S.length_pos m2
  have hsub : S.isViolentOn m1 (S.length m1 - S.length m2) (S.length m1) :=
    S.isViolentOn_sub h1 (by linarith) (by linarith) le_rfl
  have hend : S.vel m1 (S.length m1) = S.vel m2 (S.length m2) :=
    S.proposition_IV_part1 m1 m2 hb h1 h2
  have heq : S.EqualMotionOn m1 m2 (S.length m1 - S.length m2) (S.length m1) 0 (S.length m2) := by
    apply S.supposition_II_violent_equalMotion
    · exact hb
    · exact hsub
    · exact h2
    · ring
    · simp only [hend, true_or]
  have hvel0 : S.vel m1 (S.length m1 - S.length m2) = S.vel m2 0 := by
    have h := (S.supposition_II_violent hb hsub h2 (by ring) (Or.inl hend)).2 0 le_rfl (by linarith)
    simpa using h
  refine ⟨heq, fun s t hs0 hs1 ht0 ht1 => ?_⟩
  have h1s : S.vel m1 (S.length m1 - S.length m2) < S.vel m1 s :=
    S.proposition_III m1 s (S.length m1 - S.length m2) h1 hs0 hs1 (by linarith)
  have h2t : S.vel m2 t ≤ S.vel m2 0 := by
    rcases eq_or_lt_of_le ht0 with rfl | htpos
    · exact le_rfl
    · exact le_of_lt (S.proposition_III m2 0 t h2 le_rfl htpos ht1)
  linarith

/-- **Propositione IV (second part)**: From the beginning of their violent motions, the similar
body that has to pass through a longer space departs strictly faster. -/
lemma proposition_IV_part2 (m1 : S.Motion) (m2 : S.Motion)
    (hb : S.simBody (S.body m1) (S.body m2))
    (h1 : S.isPureViolent m1) (h2 : S.isPureViolent m2)
    (hlen : S.length m2 < S.length m1) :
    S.vel m2 0 < S.vel m1 0 :=
  (S.proposition_IV_initial_segment_faster m1 m2 hb h1 h2 hlen).2 0 0
  le_rfl (sub_pos.mpr hlen) le_rfl (S.length_pos m2).le

/-- **Propositione IV**: All similar and equal heavy bodies arriving at the end of their
violent motions go with equal velocity, but departing from the beginning of such motions, the
one that has to pass through a longer space departs faster. -/
theorem proposition_IV (m1 : S.Motion) (m2 : S.Motion)
    (hb : S.simBody (S.body m1) (S.body m2))
    (h1 : S.isPureViolent m1) (h2 : S.isPureViolent m2) :
    S.vel m1 (S.length m1) = S.vel m2 (S.length m2) ∧
    (S.length m2 < S.length m1 → S.vel m2 0 < S.vel m1 0) :=
  ⟨S.proposition_IV_part1 m1 m2 hb h1 h2, S.proposition_IV_part2 m1 m2 hb h1 h2⟩

/-- **Propositione III, Correlario Primo**: In any pure violent motion, the body moves fastest
at the beginning and slowest at the end; and the longer the space it must traverse, the faster
it moves at the beginning. -/
theorem proposition_III_cor_1 (m : S.Motion) (hviol : S.isPureViolent m) :
    (∀ s, 0 < s → s ≤ S.length m → S.vel m s < S.vel m 0) ∧
    (∀ s, 0 ≤ s → s < S.length m → S.vel m (S.length m) < S.vel m s) ∧
    (∀ m', S.simBody (S.body m) (S.body m') → S.isPureViolent m' →
      S.length m < S.length m' → S.vel m 0 < S.vel m' 0) := by
  refine ⟨fun s h0 hL => S.proposition_III_cor_1_start m 0 s hviol h0 hL,
    fun s h0 hL => S.proposition_III_cor_1_end m (S.length m) s hviol h0 hL,
    fun m' hb hviol' hlen => S.proposition_IV_part2 m' m (S.simBody_symm hb) hviol' hviol hlen⟩

/-- **Diffinitione XIIII & Propositione IV**: If two moving powers project similar heavy bodies
across unequal violent spans, the moving powers are dissimilar and unequal, and the body
projected farther departs strictly faster. -/
lemma proposition_IV_dissimilar_powers (p1 : S.Power) (p2 : S.Power)
    (b1 : S.Body) (b2 : S.Body) (hb : S.simBody b1 b2)
    (hlen : S.length (S.launch p2 b2) < S.length (S.launch p1 b1)) :
    S.DissimilarPower p1 p2 ∧ S.vel (S.launch p2 b2) 0 < S.vel (S.launch p1 b1) 0 := by
  refine ⟨fun hsim => ?_, S.proposition_IV_part2 (S.launch p1 b1) (S.launch p2 b2)
    (by simpa [S.launch_body] using hb) (S.launch_violent p1 b1) (S.launch_violent p2 b2) hlen⟩
  have heq := (S.simPower_equalMotion hsim hb).1
  linarith

/-! ### Propositione V -/

/-- **Propositione V**: No equally heavy body can move across any nondegenerate interval of
time or space with natural and violent motion mixed together. -/
theorem proposition_V (m : S.Motion) (c : Instant) (d : Instant) (hcd : c < d) :
    ¬ (S.isNaturalOn m c d ∧ S.isViolentOn m c d) := by
  rintro ⟨hnat, hviol⟩
  have h1 : S.vel m c < S.vel m d := S.proposition_I m c d hnat le_rfl hcd le_rfl
  have h2 : S.vel m d < S.vel m c := S.proposition_III m c d hviol le_rfl hcd le_rfl
  exact lt_asymm h1 h2

/-- **Propositione V (unique transition instant)**: If a motion has a violent initial phase
`[0, d₁]` and a natural final phase `[d₂, length m]`, then `d₁ ≤ d₂`; in particular, if the two
phases cover `[0, length m]` (`d₂ ≤ d₁`), they meet at a single indivisible separating instant
`d₁ = d₂` that terminates the violent motion and begins the natural motion. -/
lemma proposition_V_boundary_unique {m : S.Motion} (d1 : Instant) (d2 : Instant)
    (hviol : S.isViolentOn m 0 d1) (hnat : S.isNaturalOn m d2 (S.length m)) :
    d1 ≤ d2 ∧ (d2 ≤ d1 → d1 = d2) := by
  have hd : d1 ≤ d2 := by
    by_contra hlt
    push Not at hlt
    have ⟨_, _, hd1_le⟩ := S.isViolentOn_bounds hviol
    have ⟨hd2_nonneg, _, _⟩ := S.isNaturalOn_bounds hnat
    exact S.proposition_V m d2 d1 hlt
      ⟨S.isNaturalOn_sub hnat le_rfl hlt.le hd1_le,
       S.isViolentOn_sub hviol hd2_nonneg hlt.le le_rfl⟩
  exact ⟨hd, fun h => le_antisymm hd h⟩

/-! ### Propositione VI -/

/-- **Propositione VI (velocity minimum)**: For an equally heavy body violently ejected into
the air and transitioning at `d` from violent motion to natural motion, its velocity at the
separating instant `d` is strictly less than at every other place `s ≠ d` of the trajectory. -/
lemma proposition_VI_vel_min (m : S.Motion) (d : Instant) (s : Instant)
    (hcomp : S.isCompoundMotion m d)
    (hs0 : 0 ≤ s) (hsL : s ≤ S.length m) (hne : s ≠ d) :
    S.vel m d < S.vel m s := by
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact S.proposition_III_cor_1_end m d s
      (by unfold TartagliaSystem.isCompoundMotion at hcomp; tauto) hs0 hlt
  · exact S.proposition_I_cor_1_start m d s
      (by unfold TartagliaSystem.isCompoundMotion at hcomp; tauto) hgt hsL

/-- **Propositione VI**: Every resistant is less damaged by an equally heavy body violently
ejected through the air at the instant `d` separating the violent motion from the natural
motion than at any other place of the trajectory. -/
theorem proposition_VI (m : S.Motion) (d : Instant) (s : Instant) (r : S.Resistant)
    (hcomp : S.isCompoundMotion m d)
    (hs0 : 0 ≤ s) (hsL : s ≤ S.length m) (hne : s ≠ d) :
    S.effect m d r < S.effect m s r := by
  have hd : 0 ≤ d ∧ d ≤ S.length m := ⟨le_of_lt hcomp.1, le_of_lt hcomp.2.1⟩
  exact S.simRes_lt_effect (S.simBody_refl _) (S.simRes_refl _)
    hd.1 hd.2 hs0 hsL (S.proposition_VI_vel_min m d s hcomp hs0 hsL hne)

/-- **Propositione VI (similar resistants)**: Comparing two similar resistants placed at the
separating instant `d` and at any other place `s ≠ d`, the one at `d` suffers strictly less
damage. -/
lemma proposition_VI_similar_resistants (m : S.Motion) (d : Instant) (s : Instant)
    (r1 : S.Resistant) (r2 : S.Resistant)
    (hr : S.simRes r1 r2) (hcomp : S.isCompoundMotion m d)
    (hs0 : 0 ≤ s) (hsL : s ≤ S.length m) (hne : s ≠ d) :
    S.effect m d r1 < S.effect m s r2 := by
  have hd0 : 0 ≤ d := hcomp.1.le
  have hdL : d ≤ S.length m := by
    first
    | exact hcomp.2.1.le
  exact S.simRes_lt_effect (S.simBody_refl (S.body m)) hr hd0 hdL hs0 hsL
    (S.proposition_VI_vel_min m d s hcomp hs0 hsL hne)

end TartagliaSystem

/-! ### Concrete Kinematic Model and Non-Vacuity Soundness Witness -/

/-- Concrete equally heavy body characterized by an identity tag and positive weight. -/
structure ConcreteBody where
  /-- Identifier distinguishing distinct individual bodies. -/
  id : ℕ
  /-- Substantial weight determining the body's similarity class. -/
  weight : ℝ
  /-- Every heavy body has strictly positive weight. -/
  weight_pos : 0 < weight

/-- Concrete stationary resistant characterized by an identity tag and positive softness. -/
structure ConcreteResistant where
  /-- Identifier distinguishing distinct individual resistants. -/
  id : ℕ
  /-- Vulnerability/softness factor determining similarity of resistants. -/
  softness : ℝ
  /-- Strictly positive softness factor. -/
  softness_pos : 0 < softness

/-- Concrete moving power characterized by an identity tag and violent projection range. -/
structure ConcretePower where
  /-- Identifier distinguishing distinct machines/propellants. -/
  id : ℕ
  /-- Violent range imparted to a projected heavy body. -/
  range : ℝ
  /-- Every moving power imparts a strictly positive violent range. -/
  range_pos : 0 < range

/-- Concrete motion trajectories in the constant-acceleration model: pure natural descent,
pure violent ascent/projection, or compound violent-then-natural trajectory. -/
inductive ConcreteMotion : Type
  | pureNatural (b : ConcreteBody) (L : ℝ) (hL : 0 < L)
  | pureViolent (b : ConcreteBody) (L : ℝ) (hL : 0 < L)
  | compound (b : ConcreteBody) (d L : ℝ) (hd : 0 < d) (hdL : d < L)

/-- Underlying body of a `ConcreteMotion`. -/
@[expose] def ConcreteMotion.body : ConcreteMotion → ConcreteBody
  | .pureNatural b _ _ => b
  | .pureViolent b _ _ => b
  | .compound b _ _ _ _ => b

/-- Total spatial length of a `ConcreteMotion`. -/
@[expose] def ConcreteMotion.length : ConcreteMotion → ℝ
  | .pureNatural _ L _ => L
  | .pureViolent _ L _ => L
  | .compound _ _ L _ _ => L

/-- Total length of every `ConcreteMotion` is strictly positive. -/
lemma ConcreteMotion.length_pos (m : ConcreteMotion) : 0 < m.length := by
  cases m with
  | pureNatural _ _ hL => exact hL
  | pureViolent _ _ hL => exact hL
  | compound _ _ _ hd hdL => exact lt_trans hd hdL

/-- Natural-motion subinterval predicate in the concrete model. -/
@[expose] def ConcreteMotion.isNaturalOn : ConcreteMotion → Instant → Instant → Prop
  | .pureNatural _ L _, a, b => 0 ≤ a ∧ a ≤ b ∧ b ≤ L
  | .pureViolent _ _ _, _, _ => False
  | .compound _ d L _ _, a, b => d ≤ a ∧ a ≤ b ∧ b ≤ L

/-- Violent-motion subinterval predicate in the concrete model. -/
@[expose] def ConcreteMotion.isViolentOn : ConcreteMotion → Instant → Instant → Prop
  | .pureNatural _ _ _, _, _ => False
  | .pureViolent _ L _, a, b => 0 ≤ a ∧ a ≤ b ∧ b ≤ L
  | .compound _ d _ _ _, a, b => 0 ≤ a ∧ a ≤ b ∧ b ≤ d

/-- Velocity `v(s) = √(v₀² + 2 g Δs)` for constant acceleration `g > 0` and minimum speed
`v₀ > 0` at the start of natural motion / end of violent motion. -/
noncomputable def kinematicVel (v₀ g : ℝ) : ConcreteMotion → Instant → ℝ
  | .pureNatural _ _ _, s => √(v₀ ^ 2 + 2 * g * s)
  | .pureViolent _ L _, s => √(v₀ ^ 2 + 2 * g * (L - s))
  | .compound _ d _ _ _, s => √(v₀ ^ 2 + 2 * g * |s - d|)

/-- Antiderivative `∫ du / √(v₀² + 2 g u) = √(v₀² + 2 g u) / g` used to compute exact
constant-acceleration traversal times. -/
noncomputable def kinematicAntideriv (v₀ g u : ℝ) : ℝ :=
  √(v₀ ^ 2 + 2 * g * u) / g

/-- Cumulative time function along a `ConcreteMotion`. -/
noncomputable def kinematicCumTime (v₀ g : ℝ) : ConcreteMotion → Instant → ℝ
  | .pureNatural _ _ _, s => kinematicAntideriv v₀ g s
  | .pureViolent _ L _, s => -kinematicAntideriv v₀ g (L - s)
  | .compound _ d _ _ _, s =>
      if s ≤ d then -kinematicAntideriv v₀ g (d - s)
      else kinematicAntideriv v₀ g (s - d) - 2 * kinematicAntideriv v₀ g 0

/-- Exact elapsed time between instants `a` and `b` in the constant-acceleration model. -/
noncomputable def kinematicTime (v₀ g : ℝ) (m : ConcreteMotion) (a b : Instant) : ℝ :=
  kinematicCumTime v₀ g m b - kinematicCumTime v₀ g m a

/-- Concrete percussion effect `weight * softness * velocity`. -/
noncomputable def kinematicEffect (v₀ g : ℝ) (m : ConcreteMotion) (s : Instant)
    (r : ConcreteResistant) : ℝ :=
  m.body.weight * r.softness * kinematicVel v₀ g m s

/-! ### Helper Lemmas for the Concrete Model -/

/-- Bounds for `ConcreteMotion.isNaturalOn`. -/
lemma concrete_isNaturalOn_bounds (m : ConcreteMotion) (a : Instant) (b : Instant)
    (h : m.isNaturalOn a b) : 0 ≤ a ∧ a ≤ b ∧ b ≤ m.length := by
  cases m with
  | pureNatural _ _ _ => exact h
  | pureViolent _ _ _ => exact False.elim h
  | compound _ _ _ hd _ =>
    rcases h with ⟨hda, hab, hbL⟩
    exact ⟨by linarith, hab, hbL⟩

/-- Subinterval closure for `ConcreteMotion.isNaturalOn`. -/
lemma concrete_isNaturalOn_sub (m : ConcreteMotion) {a b : Instant} (c : Instant) (d : Instant)
    (h : m.isNaturalOn a b) (hac : a ≤ c) (hcd : c ≤ d) (hdb : d ≤ b) :
    m.isNaturalOn c d := by
  cases m with
  | pureNatural _ _ _ =>
    rcases h with ⟨h1, _, h3⟩
    exact ⟨by linarith, hcd, by linarith⟩
  | pureViolent _ _ _ => exact h
  | compound _ _ _ _ _ =>
    rcases h with ⟨h1, _, h3⟩
    exact ⟨by linarith, hcd, by linarith⟩

/-- Bounds for `ConcreteMotion.isViolentOn`. -/
lemma concrete_isViolentOn_bounds (m : ConcreteMotion) (a : Instant) (b : Instant)
    (h : m.isViolentOn a b) : 0 ≤ a ∧ a ≤ b ∧ b ≤ m.length := by
  cases m with
  | pureNatural _ _ _ => exact False.elim h
  | pureViolent _ _ _ => exact h
  | compound _ _ _ _ hdL => exact ⟨h.1, h.2.1, le_of_lt (lt_of_le_of_lt h.2.2 hdL)⟩

/-- Subinterval closure for `ConcreteMotion.isViolentOn`. -/
lemma concrete_isViolentOn_sub (m : ConcreteMotion) {a b : Instant} (c : Instant) (d : Instant)
    (h : m.isViolentOn a b) (hac : a ≤ c) (hcd : c ≤ d) (hdb : d ≤ b) :
    m.isViolentOn c d := by
  cases m with
  | pureNatural _ _ _ => exact h
  | pureViolent _ _ _ =>
    rcases h with ⟨ha, _, hb⟩
    exact ⟨by linarith, hcd, by linarith⟩
  | compound _ _ _ _ _ =>
    rcases h with ⟨ha, _, hb⟩
    exact ⟨by linarith, hcd, by linarith⟩

/-- Positivity of elapsed time on any nondegenerate subinterval `[a, b]` in the concrete
constant-acceleration model. -/
lemma kinematicTime_pos (v0 : ℝ) (g : ℝ) (hv0 : 0 < v0) (hg : 0 < g)
    (m : ConcreteMotion) (a : Instant) (b : Instant)
    (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ m.length) :
    0 < kinematicTime v0 g m a b := by
  have hmono : ∀ u1 u2, 0 ≤ u1 → u1 < u2 →
      kinematicAntideriv v0 g u1 < kinematicAntideriv v0 g u2 := by
    intro u1 u2 hu1 hu12
    unfold kinematicAntideriv
    apply div_lt_div_of_pos_right _ hg
    apply Real.sqrt_lt_sqrt (by positivity)
    nlinarith
  have hmono_le : ∀ u1 u2, 0 ≤ u1 → u1 ≤ u2 →
      kinematicAntideriv v0 g u1 ≤ kinematicAntideriv v0 g u2 := by
    intro u1 u2 hu1 hu12
    rcases lt_or_eq_of_le hu12 with h | rfl
    · exact le_of_lt (hmono u1 u2 hu1 h)
    · exact le_rfl
  unfold kinematicTime
  rw [sub_pos]
  cases m with
  | pureNatural b0 L hL =>
    exact hmono a b ha hab
  | pureViolent b0 L hL =>
    simp only [kinematicCumTime, ConcreteMotion.length] at hb ⊢
    exact neg_lt_neg (hmono (L - b) (L - a) (by linarith) (by linarith))
  | compound b0 d L hd hdL =>
    simp only [kinematicCumTime]
    by_cases had : a ≤ d <;> by_cases hbd : b ≤ d <;> simp only [had, hbd, ↓reduceIte]
    · exact neg_lt_neg (hmono (d - b) (d - a) (by linarith) (by linarith))
    · have h1 := hmono_le 0 (d - a) le_rfl (by linarith)
      have h2 := hmono 0 (b - d) le_rfl (by linarith)
      linarith
    · linarith
    · have h1 := hmono (a - d) (b - d) (by linarith) (by linarith)
      linarith

/-- Strict monotonicity of `kinematicVel` along any natural subinterval. -/
lemma kinematicVel_natural_lt (v0 : ℝ) (g : ℝ) (hv0 : 0 < v0) (hg : 0 < g)
    (m : ConcreteMotion) {a b : Instant} (s1 : Instant) (s2 : Instant)
    (hnat : m.isNaturalOn a b) (hs1 : a ≤ s1) (hlt : s1 < s2) (_hs2 : s2 ≤ b) :
    kinematicVel v0 g m s1 < kinematicVel v0 g m s2 := by
  cases m with
  | pureNatural _ _ _ =>
    obtain ⟨ha0, -, -⟩ := hnat
    dsimp [kinematicVel]
    apply Real.sqrt_lt_sqrt
    · nlinarith
    · nlinarith
  | pureViolent _ _ _ =>
    exact False.elim hnat
  | compound _ d _ _ _ =>
    obtain ⟨hda, -, -⟩ := hnat
    dsimp [kinematicVel]
    rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
    apply Real.sqrt_lt_sqrt
    · nlinarith
    · nlinarith

/-- Strict antitonicity of `kinematicVel` along any violent subinterval. -/
lemma kinematicVel_violent_lt (v0 : ℝ) (g : ℝ) (hv0 : 0 < v0) (hg : 0 < g)
    (m : ConcreteMotion) {a b : Instant} (s1 : Instant) (s2 : Instant)
    (hviol : m.isViolentOn a b) (_hs1 : a ≤ s1) (hlt : s1 < s2) (hs2 : s2 ≤ b) :
    kinematicVel v0 g m s2 < kinematicVel v0 g m s1 := by
  cases m with
  | pureNatural _ _ _ => exact False.elim hviol
  | pureViolent _ L _ =>
    rcases hviol with ⟨_, _, hbL⟩
    simp only [kinematicVel]
    apply Real.sqrt_lt_sqrt <;> nlinarith
  | compound _ d _ _ _ =>
    rcases hviol with ⟨_, _, hbd⟩
    simp only [kinematicVel]
    rw [abs_of_nonpos (by linarith : s2 - d ≤ 0), abs_of_nonpos (by linarith : s1 - d ≤ 0)]
    apply Real.sqrt_lt_sqrt <;> nlinarith

/-- Verification of `Suppositione II` (natural motions) in the concrete model. -/
lemma kinematic_supp_II_natural (v0 : ℝ) (g : ℝ) (hv0 : 0 < v0) (hg : 0 < g)
    (m1 : ConcreteMotion) (m2 : ConcreteMotion)
    (a1 : Instant) (b1 : Instant) (a2 : Instant) (b2 : Instant)
    (h1 : m1.isNaturalOn a1 b1) (h2 : m2.isNaturalOn a2 b2)
    (hlen : b1 - a1 = b2 - a2)
    (hv : kinematicVel v0 g m1 b1 = kinematicVel v0 g m2 b2 ∨
      kinematicVel v0 g m1 a1 = kinematicVel v0 g m2 a2) :
    kinematicTime v0 g m1 a1 b1 = kinematicTime v0 g m2 a2 b2 ∧
    ∀ δ, 0 ≤ δ → δ ≤ b1 - a1 → kinematicVel v0 g m1 (a1 + δ) = kinematicVel v0 g m2 (a2 + δ) := by
  have hform : ∀ (m : ConcreteMotion) (a b : Instant), m.isNaturalOn a b →
      ∃ d : ℝ, d ≤ a ∧ a ≤ b ∧
        (∀ s, a ≤ s → s ≤ b → kinematicVel v0 g m s = √(v0 ^ 2 + 2 * g * (s - d))) ∧
        kinematicTime v0 g m a b
            = kinematicAntideriv v0 g (b - d) - kinematicAntideriv v0 g (a - d) := by
    intro m a b h
    cases m with
    | pureNatural _ L _ =>
      rcases h with ⟨ha, hab, _⟩
      refine ⟨0, ha, hab, ?_, ?_⟩
      · intro s _ _
        simp [kinematicVel]
      · simp [kinematicTime, kinematicCumTime]
    | pureViolent _ _ _ => exact False.elim h
    | compound body d L hd_pos hdL =>
      rcases h with ⟨hd, hab, _⟩
      refine ⟨d, hd, hab, ?_, ?_⟩
      · intro s hsa _
        simp only [kinematicVel]
        rw [abs_of_nonneg (by linarith)]
      · have hcum : ∀ s, d ≤ s →
            kinematicCumTime v0 g (.compound body d L hd_pos hdL) s =
              kinematicAntideriv v0 g (s - d) - 2 * kinematicAntideriv v0 g 0 := by
          intro s hds
          simp only [kinematicCumTime]
          split_ifs with hsd
          · have hEq : s = d := le_antisymm hsd hds
            subst hEq
            simp only [sub_self]
            ring
          · rfl
        simp only [kinematicTime]
        rw [hcum b (le_trans hd hab), hcum a hd]
        ring
  obtain ⟨d1, hd1, hab1, hvel1, htime1⟩ := hform m1 a1 b1 h1
  obtain ⟨d2, hd2, hab2, hvel2, htime2⟩ := hform m2 a2 b2 h2
  have hshift : a1 - d1 = a2 - d2 := by
    rcases hv with hvb | hva
    · rw [hvel1 b1 hab1 le_rfl, hvel2 b2 hab2 le_rfl] at hvb
      have hsq := (Real.sqrt_inj (by nlinarith) (by nlinarith)).mp hvb
      nlinarith
    · rw [hvel1 a1 le_rfl hab1, hvel2 a2 le_rfl hab2] at hva
      have hsq := (Real.sqrt_inj (by nlinarith) (by nlinarith)).mp hva
      nlinarith
  have hbshift : b1 - d1 = b2 - d2 := by linarith
  refine ⟨?_, ?_⟩
  · rw [htime1, htime2, hbshift, hshift]
  · intro δ hδ0 hδ1
    rw [hvel1 (a1 + δ) (by linarith) (by linarith),
        hvel2 (a2 + δ) (by linarith) (by linarith)]
    have hδeq : a1 + δ - d1 = a2 + δ - d2 := by linarith
    rw [hδeq]

/-- Verification of `Suppositione II` (violent motions) in the concrete model. -/
lemma kinematic_supp_II_violent (v0 : ℝ) (g : ℝ) (hv0 : 0 < v0) (hg : 0 < g)
    (m1 : ConcreteMotion) (m2 : ConcreteMotion)
    (a1 : Instant) (b1 : Instant) (a2 : Instant) (b2 : Instant)
    (h1 : m1.isViolentOn a1 b1) (h2 : m2.isViolentOn a2 b2)
    (hlen : b1 - a1 = b2 - a2)
    (hv : kinematicVel v0 g m1 b1 = kinematicVel v0 g m2 b2 ∨
      kinematicVel v0 g m1 a1 = kinematicVel v0 g m2 a2) :
    kinematicTime v0 g m1 a1 b1 = kinematicTime v0 g m2 a2 b2 ∧
    ∀ δ, 0 ≤ δ → δ ≤ b1 - a1 → kinematicVel v0 g m1 (a1 + δ) = kinematicVel v0 g m2 (a2 + δ) := by
  have hex : ∀ (m : ConcreteMotion) (a b : Instant), m.isViolentOn a b →
      ∃ e : ℝ, (0 ≤ a ∧ a ≤ b ∧ b ≤ e) ∧
        (∀ s, a ≤ s → s ≤ b → kinematicVel v0 g m s = √(v0 ^ 2 + 2 * g * (e - s))) ∧
        kinematicTime v0 g m a b =
          kinematicAntideriv v0 g (e - a) - kinematicAntideriv v0 g (e - b) := by
    intro m a b hm
    cases m with
    | pureNatural _ _ _ => exact False.elim hm
    | pureViolent _ L _ =>
      refine ⟨L, hm, fun _ _ _ => rfl, ?_⟩
      simp only [kinematicTime, kinematicCumTime]
      ring
    | compound _ d _ _ _ =>
      refine ⟨d, hm, fun s _ hsb => ?_, ?_⟩
      · simp only [kinematicVel]
        rw [abs_of_nonpos (by linarith [hm.2.2])]
        congr 1
        ring
      · simp only [kinematicTime, kinematicCumTime,
          ite_eq_left hm.2.2, ite_eq_left (le_trans hm.2.1 hm.2.2)]
        ring
  obtain ⟨e1, hb1, hv1, ht1⟩ := hex m1 a1 b1 h1
  obtain ⟨e2, hb2, hv2, ht2⟩ := hex m2 a2 b2 h2
  have hea : e1 - a1 = e2 - a2 := by
    rcases hv with hvb | hva
    · rw [hv1 b1 hb1.2.1 le_rfl, hv2 b2 hb2.2.1 le_rfl] at hvb
      have hsq := (Real.sqrt_inj (by nlinarith [hb1.2.2]) (by nlinarith [hb2.2.2])).mp hvb
      nlinarith
    · rw [hv1 a1 le_rfl hb1.2.1, hv2 a2 le_rfl hb2.2.1] at hva
      have hsq := (Real.sqrt_inj
        (by nlinarith [hb1.2.1, hb1.2.2]) (by nlinarith [hb2.2.1, hb2.2.2])).mp hva
      nlinarith
  have heb : e1 - b1 = e2 - b2 := by linarith
  refine ⟨?_, fun δ hδ0 hδ1 => ?_⟩
  · rw [ht1, ht2, hea, heb]
  · rw [hv1 (a1 + δ) (by linarith) (by linarith), hv2 (a2 + δ) (by linarith) (by linarith)]
    have hsub : e1 - (a1 + δ) = e2 - (a2 + δ) := by linarith
    rw [hsub]

/-- Verification of `Suppositione V` (equal terminal violent effects) in the concrete model. -/
lemma kinematic_supp_V (v0 : ℝ) (g : ℝ)
    (m1 : ConcreteMotion) (m2 : ConcreteMotion)
    (r1 : ConcreteResistant) (r2 : ConcreteResistant)
    (hb : m1.body.weight = m2.body.weight) (hr : r1.softness = r2.softness)
    (h1 : m1.isViolentOn 0 m1.length) (h2 : m2.isViolentOn 0 m2.length) :
    kinematicEffect v0 g m1 m1.length r1 = kinematicEffect v0 g m2 m2.length r2 := by
  cases m1 with
  | pureNatural _ _ _ => exact False.elim h1
  | compound _ _ _ _ hdL => exact absurd h1.2.2 (not_le.mpr hdL)
  | pureViolent b1 L1 hL1 =>
    cases m2 with
    | pureNatural _ _ _ => exact False.elim h2
    | compound _ _ _ _ hdL => exact absurd h2.2.2 (not_le.mpr hdL)
    | pureViolent b2 L2 hL2 =>
      dsimp only [kinematicEffect, kinematicVel, ConcreteMotion.length, ConcreteMotion.body] at hb ⊢
      have hsoft : r1.softness = r2.softness := hr
      simp only [sub_self]
      rw [hb, hsoft]

/-- Verification of `Comuna sententia II` (equal-height natural effects) in the concrete model. -/
lemma kinematic_cn_II (v0 : ℝ) (g : ℝ)
    (m1 : ConcreteMotion) (m2 : ConcreteMotion) (h : Instant)
    (r1 : ConcreteResistant) (r2 : ConcreteResistant)
    (hb : m1.body.weight = m2.body.weight) (hr : r1.softness = r2.softness)
    (h1 : m1.isNaturalOn 0 m1.length) (h2 : m2.isNaturalOn 0 m2.length) :
    kinematicEffect v0 g m1 h r1 = kinematicEffect v0 g m2 h r2 := by
  cases m1 with
  | pureViolent _ _ _ => exact False.elim h1
  | compound _ d _ hd _ => linarith [h1.1]
  | pureNatural b1 L1 hL1 =>
    cases m2 with
    | pureViolent _ _ _ => exact False.elim h2
    | compound _ d _ hd _ => linarith [h2.1]
    | pureNatural b2 L2 hL2 =>
      dsimp only [kinematicEffect, kinematicVel, ConcreteMotion.body] at hb ⊢
      have hsoft : r1.softness = r2.softness := hr
      rw [hb, hsoft]

/-- Verification of `Comuna sententia III` (unequal-height natural effects) in the concrete
model. -/
lemma kinematic_cn_III (v0 : ℝ) (g : ℝ) (hv0 : 0 < v0) (hg : 0 < g)
    (m1 : ConcreteMotion) (m2 : ConcreteMotion) (h1 : Instant) (h2 : Instant)
    (r1 : ConcreteResistant) (r2 : ConcreteResistant)
    (hb : m1.body.weight = m2.body.weight) (hr : r1.softness = r2.softness)
    (hn1 : m1.isNaturalOn 0 m1.length) (hn2 : m2.isNaturalOn 0 m2.length)
    (hh2 : 0 ≤ h2) (hlt : h2 < h1) :
    kinematicEffect v0 g m2 h2 r2 < kinematicEffect v0 g m1 h1 r1 := by
  cases m1 with
  | pureViolent => exact False.elim hn1
  | compound _ d _ hd _ => linarith [hn1.1]
  | pureNatural b1 L1 hL1 =>
    cases m2 with
    | pureViolent => exact False.elim hn2
    | compound _ d _ hd _ => linarith [hn2.1]
    | pureNatural b2 L2 hL2 =>
      simp only [kinematicEffect, ConcreteMotion.body, kinematicVel] at hb ⊢
      rw [← hb, ← hr]
      apply mul_lt_mul_of_pos_left
      · apply Real.sqrt_lt_sqrt
        · positivity
        · nlinarith
      · exact mul_pos b1.weight_pos r1.softness_pos

/-- Verification of `Diffinitione XIIII` (similar moving powers produce equal violent motions)
in the concrete model. -/
lemma kinematic_simPower_equalMotion (v0 : ℝ) (g : ℝ)
    (p1 : ConcretePower) (p2 : ConcretePower) (b1 : ConcreteBody) (b2 : ConcreteBody)
    (hp : p1.range = p2.range) :
    (ConcreteMotion.pureViolent b1 p1.range p1.range_pos).length =
      (ConcreteMotion.pureViolent b2 p2.range p2.range_pos).length ∧
    kinematicTime v0 g (ConcreteMotion.pureViolent b1 p1.range p1.range_pos) 0
      (ConcreteMotion.pureViolent b1 p1.range p1.range_pos).length =
      kinematicTime v0 g (ConcreteMotion.pureViolent b2 p2.range p2.range_pos) 0
        (ConcreteMotion.pureViolent b2 p2.range p2.range_pos).length ∧
    ∀ δ, 0 ≤ δ → δ ≤ (ConcreteMotion.pureViolent b1 p1.range p1.range_pos).length →
      kinematicVel v0 g (ConcreteMotion.pureViolent b1 p1.range p1.range_pos) δ =
        kinematicVel v0 g (ConcreteMotion.pureViolent b2 p2.range p2.range_pos) δ := by
  refine ⟨hp, ?_, ?_⟩
  · simp only [ConcreteMotion.length, kinematicTime, kinematicCumTime, hp]
  · intro δ _ _
    simp only [kinematicVel, hp]

/-- Concrete real-valued constant-acceleration model satisfying every Definition, Supposition,
and Common Notion of Tartaglia's *La Nova Scientia*, Libro Primo. -/
noncomputable def kinematicModel (v0 g : ℝ) (hv0 : 0 < v0) (hg : 0 < g) : TartagliaSystem where
  Body := ConcreteBody
  simBodySet := {p | p.1.weight = p.2.weight}
  simBody_refl' _ := rfl
  simBody_symm' h := h.symm
  simBody_trans' h₁ h₂ := h₁.trans h₂
  Resistant := ConcreteResistant
  resistant_nonempty := ⟨⟨0, 1, one_pos⟩⟩
  simResSet := {p | p.1.softness = p.2.softness}
  simRes_refl' _ := rfl
  simRes_symm' h := h.symm
  simRes_trans' h₁ h₂ := h₁.trans h₂
  Motion := ConcreteMotion
  body := ConcreteMotion.body
  length := ConcreteMotion.length
  length_pos := ConcreteMotion.length_pos
  vel := kinematicVel v0 g
  elapsedTime := kinematicTime v0 g
  elapsedTime_self m s := sub_self _
  elapsedTime_add m a b c := by simp [kinematicTime]
  elapsedTime_pos m a b ha hab hb := kinematicTime_pos v0 g hv0 hg m a b ha hab hb
  effect := kinematicEffect v0 g
  naturalIntervals m := {p | m.isNaturalOn p.1 p.2}
  isNaturalOn_bounds' h := concrete_isNaturalOn_bounds _ _ _ h
  isNaturalOn_sub' h hac hcd hdb := concrete_isNaturalOn_sub _ _ _ h hac hcd hdb
  violentIntervals m := {p | m.isViolentOn p.1 p.2}
  isViolentOn_bounds' h := concrete_isViolentOn_bounds _ _ _ h
  isViolentOn_sub' h hac hcd hdb := concrete_isViolentOn_sub _ _ _ h hac hcd hdb
  simRes_eq_effect' hb hr _ _ _ _ hv := by
    simp only [Set.mem_ofPred_eq] at hb hr
    simp only [kinematicEffect, hb, hr, hv]
  simRes_lt_effect' {m₁ _ _ _ r₁ _} hb hr _ _ _ _ hv := by
    simp only [Set.mem_ofPred_eq] at hb hr
    simp only [kinematicEffect, ← hb, ← hr]
    exact mul_lt_mul_of_pos_left hv (mul_pos m₁.body.weight_pos r₁.softness_pos)
  Power := ConcretePower
  launch p b := ConcreteMotion.pureViolent b p.range p.range_pos
  launch_body _ _ := rfl
  launch_violent' p _ := ⟨le_rfl, le_of_lt p.range_pos, le_rfl⟩
  simPowerSet := {p | p.1.range = p.2.range}
  simPower_refl' _ := rfl
  simPower_symm' h := h.symm
  simPower_trans' h₁ h₂ := h₁.trans h₂
  simPower_equalMotion' hp _ := kinematic_simPower_equalMotion v0 g _ _ _ _ hp
  supposition_I {m _ _ r} _ _ _ _ heff := by
    exact lt_of_mul_lt_mul_left heff (le_of_lt (mul_pos m.body.weight_pos r.softness_pos))
  supposition_II_natural' _ h₁ h₂ hlen hv :=
    kinematic_supp_II_natural v0 g hv0 hg _ _ _ _ _ _ h₁ h₂ hlen hv
  supposition_II_violent' _ h₁ h₂ hlen hv :=
    kinematic_supp_II_violent v0 g hv0 hg _ _ _ _ _ _ h₁ h₂ hlen hv
  supposition_III' {m₁ _ _ _ r₁ _} hb hr _ _ _ _ heff := by
    simp only [Set.mem_ofPred_eq] at hb hr
    simp only [kinematicEffect, ← hb, ← hr] at heff
    exact mul_left_cancel₀ (ne_of_gt (mul_pos m₁.body.weight_pos r₁.softness_pos)) heff
  supposition_IV' {m₁ _ _ _ r₁ _} hb hr _ _ _ _ heff := by
    simp only [Set.mem_ofPred_eq] at hb hr
    simp only [kinematicEffect, ← hb, ← hr] at heff
    exact lt_of_mul_lt_mul_left heff (le_of_lt (mul_pos m₁.body.weight_pos r₁.softness_pos))
  supposition_V' hb hr h₁ h₂ := kinematic_supp_V v0 g _ _ _ _ hb hr h₁ h₂
  common_notion_I' {m _ _ _ _ r} hnat hs₁ hlt hs₂ := by
    exact mul_lt_mul_of_pos_left (kinematicVel_natural_lt v0 g hv0 hg m _ _ hnat hs₁ hlt hs₂)
      (mul_pos m.body.weight_pos r.softness_pos)
  common_notion_II' hb hr h₁ h₂ _ _ _ := kinematic_cn_II v0 g _ _ _ _ _ hb hr h₁ h₂
  common_notion_III' hb hr h₁ h₂ hh₂ hlt _ _ :=
    kinematic_cn_III v0 g hv0 hg _ _ _ _ _ _ hb hr h₁ h₂ hh₂ hlt
  common_notion_IV' {m _ _ _ _ r} hviol hs₁ hlt hs₂ := by
    exact mul_lt_mul_of_pos_left (kinematicVel_violent_lt v0 g hv0 hg m _ _ hviol hs₁ hlt hs₂)
      (mul_pos m.body.weight_pos r.softness_pos)

/-- **Non-vacuity and soundness theorem**: There exists a `TartagliaSystem` possessing
distinct similar heavy bodies, distinct dissimilar heavy bodies, distinct similar resistants,
dissimilar moving powers, pure natural motions of unequal heights, pure violent motions of
unequal spans, and a compound violent-then-natural trajectory with a separating instant. -/
theorem exists_nontrivial_tartagliaSystem :
    ∃ S : TartagliaSystem,
      (∃ b₁ b₂ : S.Body, b₁ ≠ b₂ ∧ S.simBody b₁ b₂) ∧
      (∃ b₁ b₂ : S.Body, ¬ S.simBody b₁ b₂) ∧
      (∃ r₁ r₂ : S.Resistant, r₁ ≠ r₂ ∧ S.simRes r₁ r₂) ∧
      (∃ p₁ p₂ : S.Power, S.DissimilarPower p₁ p₂) ∧
      (∃ m₁ m₂ : S.Motion, S.simBody (S.body m₁) (S.body m₂) ∧
        S.isPureNatural m₁ ∧ S.isPureNatural m₂ ∧ S.length m₂ < S.length m₁) ∧
      (∃ m₁ m₂ : S.Motion, S.simBody (S.body m₁) (S.body m₂) ∧
        S.isPureViolent m₁ ∧ S.isPureViolent m₂ ∧ S.length m₂ < S.length m₁) ∧
      (∃ (m : S.Motion) (d : Instant), S.isCompoundMotion m d) := by
  let b0 : ConcreteBody := ⟨0, 1, one_pos⟩
  let b1 : ConcreteBody := ⟨1, 1, one_pos⟩
  let b2 : ConcreteBody := ⟨2, 2, two_pos⟩
  refine ⟨kinematicModel 1 1 one_pos one_pos, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨b0, b1, ?_, rfl⟩
    intro h
    have h0 := congrArg ConcreteBody.id h
    norm_num [b0, b1] at h0
  · refine ⟨b0, b2, ?_⟩
    change (1 : ℝ) ≠ 2
    norm_num
  · refine ⟨⟨0, 1, one_pos⟩, ⟨1, 1, one_pos⟩, ?_, rfl⟩
    intro h
    have h0 := congrArg ConcreteResistant.id h
    norm_num at h0
  · refine ⟨⟨0, 1, one_pos⟩, ⟨1, 2, two_pos⟩, ?_⟩
    change (1 : ℝ) ≠ 2
    norm_num
  · refine ⟨ConcreteMotion.pureNatural b0 2 two_pos,
      ConcreteMotion.pureNatural b0 1 one_pos, rfl,
      ⟨le_rfl, le_of_lt two_pos, le_rfl⟩, ⟨le_rfl, le_of_lt one_pos, le_rfl⟩, ?_⟩
    change (1 : ℝ) < 2
    norm_num
  · refine ⟨ConcreteMotion.pureViolent b0 2 two_pos,
      ConcreteMotion.pureViolent b0 1 one_pos, rfl,
      ⟨le_rfl, le_of_lt two_pos, le_rfl⟩, ⟨le_rfl, le_of_lt one_pos, le_rfl⟩, ?_⟩
    change (1 : ℝ) < 2
    norm_num
  · refine ⟨ConcreteMotion.compound b0 1 2 one_pos (by norm_num), 1,
      one_pos, by change (1 : ℝ) < 2; norm_num, ⟨le_rfl, le_of_lt one_pos, le_rfl⟩,
      ⟨le_rfl, by change (1 : ℝ) ≤ 2; norm_num, le_rfl⟩⟩

end Papers.tartaglia_nova_scientia_1537
