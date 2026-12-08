/-
Copyright (c) 2026 Carles Marín. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Carles Marín
-/
module

public import Mathlib.Data.Finset.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Filter
public import Mathlib.Data.Finset.Range
public import Mathlib.Data.Nat.ModEq
public import Mathlib.Logic.Function.Iterate
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.SplitIfs

/-!
# Zagier's windmill involution is a folded Farey reduction map

Zagier's "one-sentence proof" of Fermat's two-squares theorem [Zagier1990] uses the involution
```
(x, y, z) ↦ (x + 2 * z, z, y - x - z) if x < y - z
            (2 * y - x, y, x - y + z) if y - z < x < 2 * y
            (x - 2 * y, x - y + z, y) if x > 2 * y
```
on the set `S(n) = {(x, y, z) : ℤ × ℤ × ℤ | 0 < x, 0 < y, 0 < z, x ^ 2 + 4 * y * z = n}`.
This file proves that, for `n ≡ 1 (mod 4)` not a perfect square, the map `g = windmill ∘ τ`
(where `τ (x, y, z) = (x, z, y)`) is conjugate, through `toForm (x, y, z) = [y, x, -z]`, to the
reduction map `Φ` on indefinite binary quadratic forms of discriminant `n`, folded by the
involution `ι [A, B, C] = [-C, -B, -A]` (see `WindmillFarey.T5_semiconj` and
`WindmillFarey.B4_orbit`). The `Φ` used here (`WindmillFarey.phi`) is the inverse of the map `Φ`
of Choie–Zagier (1993, §1.1); the latter is `WindmillFarey.phiInv`.

The main results are:
* `WindmillFarey.T1_disc`, `WindmillFarey.T1_simple`: `Φ` preserves the discriminant and the set
  of forms `[A, B, C]` with `A > 0 > C`.
* `WindmillFarey.T4_windmill_farey`, `WindmillFarey.T5_semiconj`: the semiconjugacy.
* `WindmillFarey.B1_phi_act`, `WindmillFarey.B2_left`, `WindmillFarey.B2_right`: `Φ` is a change
  of variables in `SL₂(ℤ)` and is bijective on simple forms, with inverse `phiInv`.
* `WindmillFarey.B3_g_inj`, `WindmillFarey.B4_orbit`, `WindmillFarey.B5_iter`,
  `WindmillFarey.B5_fixed`: injectivity of `g`, its orbits are the folded `Φ`-orbits, and `τ`
  reverses the orientation of each orbit.
* `WindmillFarey.B6_cor9`: every point of the `g`-orbit of `(1, 1, (n - 1) / 4)` gives a form
  representing `1` or `-1`.
* `WindmillFarey.C11_count`: in a finite `g`-orbit of minimal length `L` containing `τ t`, the
  maps `τ` and `windmill` have exactly two fixed points between them.
* `WindmillFarey.sEnum_spec`: a computable enumeration of `S(n)`, used to check by `decide +kernel`
  the orbit decompositions for `n = 21, 229, 257, 401`.

## References

* [Don Zagier, *A one-sentence proof that every prime `p ≡ 1 (mod 4)` is a sum of two squares*][Zagier1990]
* Y. J. Choie and D. Zagier, *Rational period functions for `PSL(2, ℤ)`*, Contemp. Math. 143
  (1993), 89-108, §1.1. doi:10.1090/conm/143/00992

See also `Archive/ZagierTwoSquares.lean`, which defines the piecewise involution on `Triple k`;
the definitions here are independent of it and include the composition with `τ`.
-/

@[expose] public section

namespace WindmillFarey

/-- Zagier's piecewise involution on `ℤ × ℤ × ℤ`. -/
def windmill (t : ℤ × ℤ × ℤ) : ℤ × ℤ × ℤ :=
  if t.1 < t.2.1 - t.2.2 then (t.1 + 2 * t.2.2, t.2.2, t.2.1 - t.1 - t.2.2)
  else if t.1 < 2 * t.2.1 then (2 * t.2.1 - t.1, t.2.1, t.1 - t.2.1 + t.2.2)
  else (t.1 - 2 * t.2.1, t.1 - t.2.1 + t.2.2, t.2.1)

/-- The involution `(x, y, z) ↦ (x, z, y)`. -/
def tau (t : ℤ × ℤ × ℤ) : ℤ × ℤ × ℤ := (t.1, t.2.2, t.2.1)

/-- The composition `windmill ∘ tau`. -/
def g (t : ℤ × ℤ × ℤ) : ℤ × ℤ × ℤ := windmill (tau t)

/-- The quadratic form `[y, x, -z]` attached to a triple `(x, y, z)`. -/
def toForm (t : ℤ × ℤ × ℤ) : ℤ × ℤ × ℤ := (t.2.1, t.1, -t.2.2)

/-- The triple attached to a quadratic form: inverse of `toForm`. -/
def ofForm (Q : ℤ × ℤ × ℤ) : ℤ × ℤ × ℤ := (Q.2.1, Q.1, -Q.2.2)

/-- The reduction map `Φ` on forms `[A, B, C]`. -/
def phi (Q : ℤ × ℤ × ℤ) : ℤ × ℤ × ℤ :=
  if Q.1 + Q.2.1 + Q.2.2 < 0 then (Q.1, Q.2.1 + 2 * Q.1, Q.1 + Q.2.1 + Q.2.2)
  else (Q.1 + Q.2.1 + Q.2.2, Q.2.1 + 2 * Q.2.2, Q.2.2)

/-- The involution `ι [A, B, C] = [-C, -B, -A]`. -/
def iota (Q : ℤ × ℤ × ℤ) : ℤ × ℤ × ℤ := (-Q.2.2, -Q.2.1, -Q.1)

/-- The representative of `{Q, ι Q}` with positive middle coefficient. -/
def rep (Q : ℤ × ℤ × ℤ) : ℤ × ℤ × ℤ := if 0 < Q.2.1 then Q else iota Q

/-- The discriminant `B ^ 2 - 4 * A * C` of the form `[A, B, C]`. -/
def disc (Q : ℤ × ℤ × ℤ) : ℤ := Q.2.1 ^ 2 - 4 * Q.1 * Q.2.2

/-- A form `[A, B, C]` is simple if `A > 0` and `C < 0`. -/
def simple (Q : ℤ × ℤ × ℤ) : Prop := 0 < Q.1 ∧ Q.2.2 < 0

/-- If `A + B + C = 0` the discriminant is the square `(A - C) ^ 2`. -/
lemma disc_of_sum_zero {A B C : ℤ} (h : A + B + C = 0) : B ^ 2 - 4 * A * C = (A - C) ^ 2 := by
  have : B = -A - C := by omega
  subst this; ring

theorem T1_disc (Q : ℤ × ℤ × ℤ) : disc (phi Q) = disc Q := by
  obtain ⟨A, B, C⟩ := Q
  unfold disc phi
  split_ifs <;> simp <;> ring

theorem T1_simple (n : ℤ) (hn : ∀ k : ℤ, k ^ 2 ≠ n) (Q : ℤ × ℤ × ℤ)
    (hs : simple Q) (hd : disc Q = n) : simple (phi Q) := by
  obtain ⟨A, B, C⟩ := Q
  obtain ⟨hA, hC⟩ := hs
  simp only at hA hC
  unfold disc at hd
  simp only at hd
  unfold simple phi
  by_cases h : A + B + C < 0
  · simp [h]; omega
  · have h0 : A + B + C ≠ 0 := by
      intro h0
      exact hn (A - C) ((disc_of_sum_zero h0).symm.trans hd)
    simp [h]; omega

theorem T2_invol (Q : ℤ × ℤ × ℤ) : iota (iota Q) = Q := by
  obtain ⟨A, B, C⟩ := Q
  simp [iota]

theorem T2_disc (Q : ℤ × ℤ × ℤ) : disc (iota Q) = disc Q := by
  obtain ⟨A, B, C⟩ := Q
  unfold disc iota; simp; ring

theorem T2_simple (Q : ℤ × ℤ × ℤ) (h : simple Q) : simple (iota Q) := by
  obtain ⟨A, B, C⟩ := Q
  unfold simple iota at *; simp at *; omega

theorem T2_ne (Q : ℤ × ℤ × ℤ) (h : Q.2.1 ≠ 0) : iota Q ≠ Q := by
  obtain ⟨A, B, C⟩ := Q
  simp only [iota, ne_eq, Prod.mk.injEq, not_and] at *
  intro _ h2 _; omega

theorem T3_comm (Q : ℤ × ℤ × ℤ) (h : Q.1 + Q.2.1 + Q.2.2 ≠ 0) :
    phi (iota Q) = iota (phi Q) := by
  obtain ⟨A, B, C⟩ := Q
  simp only at h
  unfold phi iota
  by_cases h1 : A + B + C < 0
  · have h2 : ¬ (-C + -B + -A < 0) := by omega
    simp [h1, h2]; constructor <;> ring
  · have h2 : -C + -B + -A < 0 := by omega
    simp [h1, h2]; constructor <;> ring

theorem T4_windmill_farey (n : ℤ) (hn : ∀ k : ℤ, k ^ 2 ≠ n) (h4 : n % 4 = 1)
    (x y z : ℤ) (hx : 0 < x) (hy : 0 < y) (_hz : 0 < z) (hxyz : x ^ 2 + 4 * y * z = n) :
    toForm (g (x, y, z)) = rep (phi (toForm (x, y, z))) := by
  have e1 : x ≠ z - y := by
    intro h
    exact hn (x + 2 * y) (by subst h; rw [← hxyz]; ring)
  have e2 : x ≠ 2 * z := by
    intro h
    obtain ⟨m, hm⟩ : ∃ m, n = 4 * m := ⟨z * z + y * z, by rw [← hxyz, h]; ring⟩
    omega
  unfold g tau windmill toForm phi rep iota
  dsimp only
  split_ifs <;> simp only [Prod.mk.injEq, true_and, and_true] at * <;> omega

lemma rep_iota (P : ℤ × ℤ × ℤ) (h : P.2.1 ≠ 0) : rep (iota P) = rep P := by
  obtain ⟨A, B, C⟩ := P
  simp only at h
  unfold rep iota
  dsimp only
  split_ifs <;> simp only [Prod.mk.injEq, neg_neg] <;> omega

lemma B_ne_zero (n : ℤ) (h4 : n % 4 = 1) (Q : ℤ × ℤ × ℤ) (hd : disc Q = n) : Q.2.1 ≠ 0 := by
  obtain ⟨A, B, C⟩ := Q
  unfold disc at hd
  simp only at hd ⊢
  intro hB
  subst hB
  obtain ⟨m, hm⟩ : ∃ m, n = 4 * m := ⟨-(A * C), by rw [← hd]; ring⟩
  omega

lemma toForm_ofForm (Q : ℤ × ℤ × ℤ) : toForm (ofForm Q) = Q := by
  obtain ⟨A, B, C⟩ := Q
  simp [toForm, ofForm]

lemma T4_form (n : ℤ) (hn : ∀ k : ℤ, k ^ 2 ≠ n) (h4 : n % 4 = 1) (R : ℤ × ℤ × ℤ)
    (hRs : simple R) (hRd : disc R = n) (hRb : 0 < R.2.1) :
    toForm (g (ofForm R)) = rep (phi R) := by
  obtain ⟨A, B, C⟩ := R
  obtain ⟨h1, h2⟩ := hRs
  have h1' : 0 < A := h1
  have h2' : C < 0 := h2
  have hb' : 0 < B := hRb
  have hd' : B ^ 2 - 4 * A * C = n := hRd
  have h := T4_windmill_farey n hn h4 B A (-C) hb' h1' (by omega) (by rw [← hd']; ring)
  have e : toForm (B, A, -C) = (A, B, C) := by simp [toForm]
  rw [e] at h
  exact h

theorem T5_semiconj (n : ℤ) (hn : ∀ k : ℤ, k ^ 2 ≠ n) (h4 : n % 4 = 1) (Q : ℤ × ℤ × ℤ)
    (hs : simple Q) (hd : disc Q = n) :
    toForm (g (ofForm (rep Q))) = rep (phi Q) := by
  have hB : Q.2.1 ≠ 0 := B_ne_zero n h4 Q hd
  -- `R := rep Q` is simple, has discriminant `n` and `B > 0`
  have hR : simple (rep Q) ∧ disc (rep Q) = n ∧ 0 < (rep Q).2.1 := by
    unfold rep
    by_cases hb : 0 < Q.2.1
    · simp [hb]; exact ⟨hs, hd⟩
    · have hb' : 0 < (iota Q).2.1 := by
        obtain ⟨A, B, C⟩ := Q; simp only [iota] at *; omega
      simp [hb]
      exact ⟨T2_simple Q hs, (T2_disc Q).trans hd, hb'⟩
  obtain ⟨hRs, hRd, hRb⟩ := hR
  have key : toForm (g (ofForm (rep Q))) = rep (phi (rep Q)) :=
    T4_form n hn h4 (rep Q) hRs hRd hRb
  rw [key]
  by_cases hb : 0 < Q.2.1
  · have : rep Q = Q := by simp [rep, hb]
    rw [this]
  · have this : rep Q = iota Q := by simp [rep, hb]
    have h0 : Q.1 + Q.2.1 + Q.2.2 ≠ 0 := by
      intro h0
      exact hn (Q.1 - Q.2.2) ((disc_of_sum_zero h0).symm.trans hd)
    have hP : (phi Q).2.1 ≠ 0 := B_ne_zero n h4 _ ((T1_disc Q).trans hd)
    rw [this, T3_comm Q h0, rep_iota _ hP]

/-! ## Phase B: orbit structure -/

/-- Coefficients of `Q(aX + bY, cX + dY)`. -/
def act (Q : ℤ × ℤ × ℤ) (a b c d : ℤ) : ℤ × ℤ × ℤ :=
  (Q.1 * a ^ 2 + Q.2.1 * a * c + Q.2.2 * c ^ 2,
   2 * Q.1 * a * b + Q.2.1 * (a * d + b * c) + 2 * Q.2.2 * c * d,
   Q.1 * b ^ 2 + Q.2.1 * b * d + Q.2.2 * d ^ 2)

/-- The value `Q(u, v)`. -/
def eval (Q : ℤ × ℤ × ℤ) (u v : ℤ) : ℤ := Q.1 * u ^ 2 + Q.2.1 * u * v + Q.2.2 * v ^ 2

theorem act_eval (Q : ℤ × ℤ × ℤ) (a b c d u v : ℤ) :
    eval (act Q a b c d) u v = eval Q (a * u + b * v) (c * u + d * v) := by
  obtain ⟨A, B, C⟩ := Q
  simp only [eval, act]; ring

theorem act_disc (Q : ℤ × ℤ × ℤ) (a b c d : ℤ) (h : a * d - b * c = 1 ∨ a * d - b * c = -1) :
    disc (act Q a b c d) = disc Q := by
  obtain ⟨A, B, C⟩ := Q
  have key : disc (act (A, B, C) a b c d) = (a * d - b * c) ^ 2 * disc (A, B, C) := by
    simp only [disc, act]; ring
  rw [key]
  rcases h with h | h <;> rw [h] <;> ring

theorem act_comp (Q : ℤ × ℤ × ℤ) (a b c d a' b' c' d' : ℤ) :
    act (act Q a b c d) a' b' c' d' =
      act Q (a * a' + b * c') (a * b' + b * d') (c * a' + d * c') (c * b' + d * d') := by
  obtain ⟨A, B, C⟩ := Q
  simp only [act, Prod.mk.injEq]
  refine ⟨by ring, by ring, by ring⟩

theorem act_id (Q : ℤ × ℤ × ℤ) : act Q 1 0 0 1 = Q := by
  obtain ⟨A, B, C⟩ := Q
  simp only [act, Prod.mk.injEq]
  refine ⟨by ring, by ring, by ring⟩

/-- B1, first branch: if `A + B + C < 0`, then `Φ Q = Q(X + Y, Y)`. -/
theorem B1_case1 (Q : ℤ × ℤ × ℤ) (h : Q.1 + Q.2.1 + Q.2.2 < 0) : phi Q = act Q 1 1 0 1 := by
  obtain ⟨A, B, C⟩ := Q
  unfold phi act
  simp only [h, ↓reduceIte, Prod.mk.injEq]
  refine ⟨by ring, by ring, by ring⟩

/-- B1, second branch: if `A + B + C ≥ 0`, then `Φ Q = Q(X, X + Y)`. -/
theorem B1_case2 (Q : ℤ × ℤ × ℤ) (h : ¬ (Q.1 + Q.2.1 + Q.2.2 < 0)) :
    phi Q = act Q 1 0 1 1 := by
  obtain ⟨A, B, C⟩ := Q
  unfold phi act
  simp only [h, ↓reduceIte, Prod.mk.injEq]
  refine ⟨by ring, by ring, by ring⟩

/-- B1: `Φ` is a change of variables in `SL₂(ℤ)`. -/
theorem B1_phi_act (Q : ℤ × ℤ × ℤ) :
    ∃ a b c d : ℤ, a * d - b * c = 1 ∧ phi Q = act Q a b c d := by
  by_cases h : Q.1 + Q.2.1 + Q.2.2 < 0
  · exact ⟨1, 1, 0, 1, by norm_num, B1_case1 Q h⟩
  · exact ⟨1, 0, 1, 1, by norm_num, B1_case2 Q h⟩

/-- The inverse of `Φ` (the map `Φ` of Choie–Zagier). -/
def phiInv (Q : ℤ × ℤ × ℤ) : ℤ × ℤ × ℤ :=
  if Q.1 + Q.2.2 < Q.2.1 then (Q.1, Q.2.1 - 2 * Q.1, Q.2.2 + Q.1 - Q.2.1)
  else (Q.1 - Q.2.1 + Q.2.2, Q.2.1 - 2 * Q.2.2, Q.2.2)

theorem B2_left (Q : ℤ × ℤ × ℤ) (hs : simple Q) : phiInv (phi Q) = Q := by
  obtain ⟨A, B, C⟩ := Q
  unfold simple at hs
  simp only at hs
  obtain ⟨hA, hC⟩ := hs
  unfold phi phiInv
  split_ifs <;> dsimp only at * <;> simp only [Prod.mk.injEq, true_and, and_true] <;> omega

lemma B_ne_AC (n : ℤ) (hn : ∀ k : ℤ, k ^ 2 ≠ n) (Q : ℤ × ℤ × ℤ) (hd : disc Q = n) :
    Q.2.1 ≠ Q.1 + Q.2.2 := by
  obtain ⟨A, B, C⟩ := Q
  unfold disc at hd
  simp only at hd ⊢
  intro h
  subst h
  exact hn (A - C) (by rw [← hd]; ring)

theorem B2_right (n : ℤ) (hn : ∀ k : ℤ, k ^ 2 ≠ n) (Q : ℤ × ℤ × ℤ)
    (hs : simple Q) (hd : disc Q = n) : phi (phiInv Q) = Q := by
  have hne := B_ne_AC n hn Q hd
  obtain ⟨A, B, C⟩ := Q
  unfold simple at hs
  simp only at hs hne
  obtain ⟨hA, hC⟩ := hs
  unfold phi phiInv
  split_ifs <;> dsimp only at * <;> simp only [Prod.mk.injEq, true_and, and_true] <;> omega

theorem B2_disc (Q : ℤ × ℤ × ℤ) : disc (phiInv Q) = disc Q := by
  obtain ⟨A, B, C⟩ := Q
  unfold disc phiInv
  split_ifs <;> simp <;> ring

theorem B2_simple (n : ℤ) (hn : ∀ k : ℤ, k ^ 2 ≠ n) (Q : ℤ × ℤ × ℤ)
    (hs : simple Q) (hd : disc Q = n) : simple (phiInv Q) := by
  have hne := B_ne_AC n hn Q hd
  obtain ⟨A, B, C⟩ := Q
  unfold simple at hs
  simp only at hs hne
  obtain ⟨hA, hC⟩ := hs
  unfold simple phiInv
  split_ifs <;> dsimp only at * <;> omega

/-! ### B3: `g` is injective on `S(n)` -/

/-- `t ∈ S(n)`: `0 < x`, `0 < y`, `0 < z` and `x ^ 2 + 4 * y * z = n`. -/
def InS (n : ℤ) (t : ℤ × ℤ × ℤ) : Prop :=
  0 < t.1 ∧ 0 < t.2.1 ∧ 0 < t.2.2 ∧ t.1 ^ 2 + 4 * t.2.1 * t.2.2 = n

lemma InS_excl (n : ℤ) (hn : ∀ k : ℤ, k ^ 2 ≠ n) (h4 : n % 4 = 1) (t : ℤ × ℤ × ℤ)
    (ht : InS n t) : t.1 ≠ t.2.1 - t.2.2 ∧ t.1 ≠ 2 * t.2.1 := by
  obtain ⟨x, y, z⟩ := t
  obtain ⟨hx, hy, hz, he⟩ := ht
  simp only at hx hy hz he ⊢
  constructor
  · intro h
    exact hn (y + z) (by rw [← he, h]; ring)
  · intro h
    obtain ⟨m, hm⟩ : ∃ m, n = 4 * m := ⟨y * y + y * z, by rw [← he, h]; ring⟩
    omega

theorem windmill_mem (n : ℤ) (hn : ∀ k : ℤ, k ^ 2 ≠ n) (h4 : n % 4 = 1) (t : ℤ × ℤ × ℤ)
    (ht : InS n t) : InS n (windmill t) := by
  obtain ⟨e1, e2⟩ := InS_excl n hn h4 t ht
  obtain ⟨x, y, z⟩ := t
  obtain ⟨hx, hy, hz, he⟩ := ht
  simp only at hx hy hz he e1 e2
  unfold windmill
  split_ifs <;> dsimp only at * <;> unfold InS <;> dsimp only <;>
    refine ⟨by omega, by omega, by omega, by linear_combination he⟩

theorem windmill_windmill (n : ℤ) (hn : ∀ k : ℤ, k ^ 2 ≠ n) (h4 : n % 4 = 1)
    (t : ℤ × ℤ × ℤ) (ht : InS n t) : windmill (windmill t) = t := by
  obtain ⟨e1, e2⟩ := InS_excl n hn h4 t ht
  obtain ⟨x, y, z⟩ := t
  obtain ⟨hx, hy, hz, he⟩ := ht
  simp only at hx hy hz he e1 e2
  unfold windmill
  split_ifs <;> dsimp only at * <;> simp only [Prod.mk.injEq, true_and, and_true] <;> omega

theorem tau_tau (t : ℤ × ℤ × ℤ) : tau (tau t) = t := by
  obtain ⟨x, y, z⟩ := t
  rfl

theorem tau_mem (n : ℤ) (t : ℤ × ℤ × ℤ) (ht : InS n t) : InS n (tau t) := by
  obtain ⟨x, y, z⟩ := t
  obtain ⟨hx, hy, hz, he⟩ := ht
  exact ⟨hx, hz, hy, by show x ^ 2 + 4 * z * y = n; simp only at he; linear_combination he⟩

theorem g_mem (n : ℤ) (hn : ∀ k : ℤ, k ^ 2 ≠ n) (h4 : n % 4 = 1) (t : ℤ × ℤ × ℤ)
    (ht : InS n t) : InS n (g t) :=
  windmill_mem n hn h4 _ (tau_mem n t ht)

theorem B3_windmill_inj (n : ℤ) (hn : ∀ k : ℤ, k ^ 2 ≠ n) (h4 : n % 4 = 1)
    (a b : ℤ × ℤ × ℤ) (ha : InS n a) (hb : InS n b) (h : windmill a = windmill b) : a = b := by
  have := congrArg windmill h
  rwa [windmill_windmill n hn h4 a ha, windmill_windmill n hn h4 b hb] at this

theorem B3_g_inj (n : ℤ) (hn : ∀ k : ℤ, k ^ 2 ≠ n) (h4 : n % 4 = 1)
    (a b : ℤ × ℤ × ℤ) (ha : InS n a) (hb : InS n b) (h : g a = g b) : a = b := by
  have := B3_windmill_inj n hn h4 (tau a) (tau b) (tau_mem n a ha) (tau_mem n b hb) h
  have := congrArg tau this
  rwa [tau_tau, tau_tau] at this

/-! ### B4: Theorem 6, combinatorial form -/

lemma ofForm_toForm (t : ℤ × ℤ × ℤ) : ofForm (toForm t) = t := by
  obtain ⟨x, y, z⟩ := t
  simp [toForm, ofForm]

lemma toForm_props (n : ℤ) (t : ℤ × ℤ × ℤ) (ht : InS n t) :
    simple (toForm t) ∧ disc (toForm t) = n ∧ 0 < (toForm t).2.1 := by
  obtain ⟨x, y, z⟩ := t
  obtain ⟨hx, hy, hz, he⟩ := ht
  simp only at hx hy hz he
  refine ⟨⟨hy, by simp only [toForm]; omega⟩, ?_, hx⟩
  simp only [disc, toForm]
  rw [← he]; ring

lemma phi_iter_simple (n : ℤ) (hn : ∀ k : ℤ, k ^ 2 ≠ n) (Q : ℤ × ℤ × ℤ)
    (hs : simple Q) (hd : disc Q = n) (k : ℕ) :
    simple (phi^[k] Q) ∧ disc (phi^[k] Q) = n := by
  induction k with
  | zero => exact ⟨hs, hd⟩
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact ⟨T1_simple n hn _ ih.1 ih.2, (T1_disc _).trans ih.2⟩

theorem B4_orbit (n : ℤ) (hn : ∀ k : ℤ, k ^ 2 ≠ n) (h4 : n % 4 = 1) (t : ℤ × ℤ × ℤ)
    (ht : InS n t) (k : ℕ) : toForm (g^[k] t) = rep (phi^[k] (toForm t)) := by
  obtain ⟨hs, hd, hb⟩ := toForm_props n t ht
  induction k with
  | zero => simp [rep, hb]
  | succ k ih =>
    obtain ⟨hs', hd'⟩ := phi_iter_simple n hn _ hs hd k
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    have h1 : g^[k] t = ofForm (rep (phi^[k] (toForm t))) := by rw [← ih, ofForm_toForm]
    rw [h1]
    exact T5_semiconj n hn h4 _ hs' hd'

/-! ### B5: `τ` and the orbits -/

theorem g_iter_mem (n : ℤ) (hn : ∀ k : ℤ, k ^ 2 ≠ n) (h4 : n % 4 = 1) (t : ℤ × ℤ × ℤ)
    (ht : InS n t) (k : ℕ) : InS n (g^[k] t) := by
  induction k with
  | zero => exact ht
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact g_mem n hn h4 _ ih

theorem g_iter_inj (n : ℤ) (hn : ∀ k : ℤ, k ^ 2 ≠ n) (h4 : n % 4 = 1) (k : ℕ) :
    ∀ a b : ℤ × ℤ × ℤ, InS n a → InS n b → g^[k] a = g^[k] b → a = b := by
  induction k with
  | zero => intro a b _ _ h; exact h
  | succ k ih =>
    intro a b ha hb h
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply] at h
    exact B3_g_inj n hn h4 a b ha hb
      (ih _ _ (g_mem n hn h4 a ha) (g_mem n hn h4 b hb) h)

theorem g_tau_g (n : ℤ) (hn : ∀ k : ℤ, k ^ 2 ≠ n) (h4 : n % 4 = 1) (v : ℤ × ℤ × ℤ)
    (hv : InS n v) : g (tau (g v)) = tau v := by
  show windmill (tau (tau (windmill (tau v)))) = tau v
  rw [tau_tau]
  exact windmill_windmill n hn h4 _ (tau_mem n v hv)

/-- `τ` sends the orbit of `t` to the orbit of `τ t`, reversing the direction:
`g ^ k (τ (g ^ k t)) = τ t`. -/
theorem B5_iter (n : ℤ) (hn : ∀ k : ℤ, k ^ 2 ≠ n) (h4 : n % 4 = 1) (t : ℤ × ℤ × ℤ)
    (ht : InS n t) (k : ℕ) : g^[k] (tau (g^[k] t)) = tau t := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply']
    rw [g_tau_g n hn h4 _ (g_iter_mem n hn h4 t ht k)]
    exact ih

/-- If the orbit of `t` contains `τ t`, it contains a fixed point of `τ` or of `windmill`. -/
theorem B5_fixed (n : ℤ) (hn : ∀ k : ℤ, k ^ 2 ≠ n) (h4 : n % 4 = 1) (t : ℤ × ℤ × ℤ)
    (ht : InS n t) (m : ℕ) (hm : g^[m] t = tau t) :
    (∃ j : ℕ, tau (g^[j] t) = g^[j] t) ∨ (∃ j : ℕ, windmill (g^[j] t) = g^[j] t) := by
  obtain ⟨k, hk | hk⟩ := Nat.even_or_odd' m
  · left
    refine ⟨k, ?_⟩
    have hu := g_iter_mem n hn h4 t ht k
    have h1 := B5_iter n hn h4 t ht k
    rw [← hm, hk, two_mul, Function.iterate_add_apply] at h1
    exact g_iter_inj n hn h4 k _ _ (tau_mem n _ hu) hu h1
  · right
    refine ⟨k + 1, ?_⟩
    have hu := g_iter_mem n hn h4 t ht k
    have h1 := B5_iter n hn h4 t ht k
    have e : m = k + (k + 1) := by omega
    rw [← hm, e, Function.iterate_add_apply, Function.iterate_succ_apply'] at h1
    have h2 := g_iter_inj n hn h4 k _ _ (tau_mem n _ hu) (g_mem n hn h4 _ hu) h1
    rw [Function.iterate_succ_apply']
    have h3 : g (g^[k] t) = windmill (tau (g^[k] t)) := rfl
    rw [← h2]
    exact (h2.trans h3).symm

/-! ### B6: Corollary 9, the easy direction -/

lemma eval_iota (Q : ℤ × ℤ × ℤ) (u v : ℤ) : eval (iota Q) u v = -eval Q v u := by
  obtain ⟨A, B, C⟩ := Q
  simp only [eval, iota]; ring

lemma phi_iter_equiv (Q : ℤ × ℤ × ℤ) (k : ℕ) :
    ∃ a b c d : ℤ, a * d - b * c = 1 ∧ phi^[k] Q = act Q a b c d := by
  induction k with
  | zero => exact ⟨1, 0, 0, 1, by norm_num, by simpa using (act_id Q).symm⟩
  | succ k ih =>
    obtain ⟨a, b, c, d, hdet, he⟩ := ih
    obtain ⟨a', b', c', d', hdet', he'⟩ := B1_phi_act (phi^[k] Q)
    refine ⟨a * a' + b * c', a * b' + b * d', c * a' + d * c', c * b' + d * d', ?_, ?_⟩
    · have : (a * a' + b * c') * (c * b' + d * d') - (a * b' + b * d') * (c * a' + d * c')
          = (a * d - b * c) * (a' * d' - b' * c') := by ring
      rw [this, hdet, hdet']; norm_num
    · rw [Function.iterate_succ_apply', he', he, act_comp]

theorem B6_cor9 (n : ℤ) (hn : ∀ k : ℤ, k ^ 2 ≠ n) (h4 : n % 4 = 1) (h1 : 1 < n)
    (t : ℤ × ℤ × ℤ) (k : ℕ) (ht : t = g^[k] (1, 1, (n - 1) / 4)) :
    ∃ u v : ℤ, eval (toForm t) u v = 1 ∨ eval (toForm t) u v = -1 := by
  have h0 : InS n ((1 : ℤ), (1 : ℤ), (n - 1) / 4) := by
    have h : 4 * ((n - 1) / 4) = n - 1 := by omega
    refine ⟨by norm_num, by norm_num, by simp only; omega, ?_⟩
    simp only
    linarith
  have hB := B4_orbit n hn h4 _ h0 k
  rw [← ht] at hB
  obtain ⟨a, b, c, d, hdet, he⟩ := phi_iter_equiv (toForm ((1 : ℤ), (1 : ℤ), (n - 1) / 4)) k
  have hv : eval (phi^[k] (toForm ((1 : ℤ), (1 : ℤ), (n - 1) / 4))) d (-c) = 1 := by
    rw [he, act_eval]
    have e1 : a * d + b * -c = 1 := by linarith
    have e2 : c * d + d * -c = 0 := by ring
    rw [e1, e2]
    simp [eval, toForm]
  rw [hB]
  unfold rep
  split_ifs
  · exact ⟨d, -c, Or.inl hv⟩
  · refine ⟨-c, d, Or.inr ?_⟩
    rw [eval_iota, hv]

/-! ## Phase C: Lemma 3 (mirror, equivalence part) and Corollary 11 (combinatorial part) -/

/-- L3: `ι Q = Q'(V, -U)` with `Q' = [-A, B, -C]`; this is `act Q' 0 1 (-1) 0`, of determinant `1`. -/
theorem L3_iota_act (Q : ℤ × ℤ × ℤ) :
    iota Q = act (-Q.1, Q.2.1, -Q.2.2) 0 1 (-1) 0 := by
  obtain ⟨A, B, C⟩ := Q
  simp only [iota, act, Prod.mk.injEq]
  refine ⟨by ring, by ring, by ring⟩

theorem L3_det : (0 : ℤ) * 0 - 1 * (-1) = 1 := by norm_num

/-- L3: `ι Q` is `SL₂(ℤ)`-equivalent to `[-A, B, -C]` (explicit matrix `(0 1; -1 0)`). -/
theorem L3_iota_equiv (Q : ℤ × ℤ × ℤ) :
    ∃ a b c d : ℤ, a * d - b * c = 1 ∧ iota Q = act (-Q.1, Q.2.1, -Q.2.2) a b c d :=
  ⟨0, 1, -1, 0, L3_det, L3_iota_act Q⟩

/-- L3, in terms of values: `(ι Q)(u, v) = Q'(v, -u)`. -/
theorem L3_eval (Q : ℤ × ℤ × ℤ) (u v : ℤ) :
    eval (iota Q) u v = eval (-Q.1, Q.2.1, -Q.2.2) v (-u) := by
  obtain ⟨A, B, C⟩ := Q
  simp only [eval, iota]; ring

/-! ### C11: fixed points of `τ` and `ω` on a special orbit -/

lemma g_iter_per (t : ℤ × ℤ × ℤ) (L : ℕ) (hper : g^[L] t = t) (i : ℕ) :
    g^[i] t = g^[i % L] t := by
  have h1 : g^[L * (i / L)] t = t := by
    rw [Function.iterate_mul]
    exact Function.iterate_fixed hper _
  have e : i = i % L + L * (i / L) := (Nat.mod_add_div i L).symm
  calc g^[i] t = g^[i % L + L * (i / L)] t := congrArg (fun k => g^[k] t) e
    _ = g^[i % L] t := by rw [Function.iterate_add_apply, h1]

/-- With minimal period `L`: `g ^ a t = g ^ b t ↔ a ≡ b (mod L)`. -/
lemma g_iter_eq_iff (n : ℤ) (hn : ∀ k : ℤ, k ^ 2 ≠ n) (h4 : n % 4 = 1) (t : ℤ × ℤ × ℤ)
    (ht : InS n t) (L : ℕ) (hL : 0 < L) (hper : g^[L] t = t)
    (hmin : ∀ k, k < L → 0 < k → g^[k] t ≠ t) (a b : ℕ) :
    g^[a] t = g^[b] t ↔ a % L = b % L := by
  constructor
  · have key : ∀ a b : ℕ, a ≤ b → g^[a] t = g^[b] t → a % L = b % L := by
      intro a b hab h
      obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab
      have h2 : g^[a] (g^[d] t) = g^[a] t := by
        rw [← Function.iterate_add_apply]; exact h.symm
      have h3 : g^[d] t = t :=
        g_iter_inj n hn h4 a _ _ (g_iter_mem n hn h4 t ht d) ht h2
      have h5 : d % L = 0 := by
        by_contra hne
        apply hmin (d % L) (Nat.mod_lt _ hL) (Nat.pos_of_ne_zero hne)
        rw [← g_iter_per t L hper d]; exact h3
      obtain ⟨q, hq⟩ := Nat.dvd_of_mod_eq_zero h5
      rw [hq, Nat.add_mul_mod_self_left]
    intro h
    rcases le_total a b with hab | hab
    · exact key a b hab h
    · exact (key b a hab h.symm).symm
  · intro h
    rw [g_iter_per t L hper a, g_iter_per t L hper b, h]

/-- `τ (g ^ j t) = g ^ (m + L' * j) t` if `g ^ m t = τ t` and `g ^ (L' + 1) t = t`. -/
lemma C11_tau (n : ℤ) (hn : ∀ k : ℤ, k ^ 2 ≠ n) (h4 : n % 4 = 1) (t : ℤ × ℤ × ℤ)
    (ht : InS n t) (L' m : ℕ) (hper : g^[L' + 1] t = t) (hm : g^[m] t = tau t) (j : ℕ) :
    tau (g^[j] t) = g^[m + L' * j] t := by
  have hu := g_iter_mem n hn h4 t ht j
  have hk := g_iter_mem n hn h4 t ht (m + L' * j)
  apply g_iter_inj n hn h4 j _ _ (tau_mem n _ hu) hk
  have h1 := B5_iter n hn h4 t ht j
  rw [h1, ← hm, ← Function.iterate_add_apply]
  have e : j + (m + L' * j) = m + (L' + 1) * j := by ring
  have h2 : g^[(L' + 1) * j] t = t := by
    rw [Function.iterate_mul]; exact Function.iterate_fixed hper _
  rw [e, Function.iterate_add_apply, h2]

lemma C11_windmill (n : ℤ) (hn : ∀ k : ℤ, k ^ 2 ≠ n) (h4 : n % 4 = 1) (t : ℤ × ℤ × ℤ)
    (ht : InS n t) (L' m : ℕ) (hper : g^[L' + 1] t = t) (hm : g^[m] t = tau t) (j : ℕ) :
    windmill (g^[j] t) = g^[m + L' * j + 1] t := by
  have h : windmill (g^[j] t) = g (tau (g^[j] t)) := by
    show _ = windmill (tau (tau _))
    rw [tau_tau]
  rw [h, C11_tau n hn h4 t ht L' m hper hm j, Function.iterate_succ_apply']

lemma cong_aux (L' m j e : ℕ) :
    (m + L' * j + e) % (L' + 1) = j % (L' + 1) ↔ (2 * j) % (L' + 1) = (m + e) % (L' + 1) := by
  have h1 : m + L' * j + e + j = (m + e) + (L' + 1) * j := by ring
  have h2 : ((m + e) + (L' + 1) * j) % (L' + 1) = (m + e) % (L' + 1) :=
    Nat.add_mul_mod_self_left (m + e) (L' + 1) j
  constructor
  · intro h
    have h3 : Nat.ModEq (L' + 1) (m + L' * j + e + j) (j + j) := Nat.ModEq.add_right j h
    unfold Nat.ModEq at h3
    rw [h1, h2] at h3
    rw [h3, two_mul]
  · intro h
    have h5 : ((m + e) + (L' + 1) * j) % (L' + 1) = (j + j) % (L' + 1) := by
      rw [h2, ← h, two_mul]
    have h6 : Nat.ModEq (L' + 1) (m + L' * j + e + j) (j + j) := by
      unfold Nat.ModEq; rw [h1]; exact h5
    exact Nat.ModEq.add_right_cancel' j h6

lemma card_two_mul_eq (L s : ℕ) :
    ((Finset.range L).filter (fun j => 2 * j = s)).card
      = if s % 2 = 0 ∧ s < 2 * L then 1 else 0 := by
  split_ifs with h
  · rw [Finset.card_eq_one]
    refine ⟨s / 2, ?_⟩
    ext j
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_singleton]
    omega
  · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro j hj
    simp only [Finset.mem_range] at hj
    omega

/-- Pure arithmetic: the number of `j < L` with `2 * j ≡ r (mod L)`, `r < L`, is
`[r even] + [r + L even]`. -/
lemma card_sol (L r : ℕ) (hL : 0 < L) (hr : r < L) :
    ((Finset.range L).filter (fun j => (2 * j) % L = r)).card
      = (if r % 2 = 0 then 1 else 0) + (if (r + L) % 2 = 0 then 1 else 0) := by
  have hsplit : (Finset.range L).filter (fun j => (2 * j) % L = r) =
      (Finset.range L).filter (fun j => 2 * j = r) ∪
        (Finset.range L).filter (fun j => 2 * j = r + L) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_union]
    constructor
    · rintro ⟨hj, h⟩
      have key : (2 * j) % L = if 2 * j < L then 2 * j else 2 * j - L := by
        split_ifs with h'
        · exact Nat.mod_eq_of_lt h'
        · rw [Nat.mod_eq_sub_mod (by omega)]; exact Nat.mod_eq_of_lt (by omega)
      rw [key] at h
      split_ifs at h
      · left; exact ⟨hj, h⟩
      · right; exact ⟨hj, by omega⟩
    · rintro (⟨hj, h⟩ | ⟨hj, h⟩)
      · refine ⟨hj, ?_⟩
        rw [h]; exact Nat.mod_eq_of_lt hr
      · refine ⟨hj, ?_⟩
        rw [h, Nat.add_mod_right]; exact Nat.mod_eq_of_lt hr
  have hdisj : Disjoint ((Finset.range L).filter (fun j => 2 * j = r))
      ((Finset.range L).filter (fun j => 2 * j = r + L)) :=
    Finset.disjoint_filter.2 (fun j _ h1 h2 => by omega)
  rw [hsplit, Finset.card_union_of_disjoint hdisj, card_two_mul_eq, card_two_mul_eq]
  split_ifs <;> omega

lemma succ_mod (m L : ℕ) (hL : 0 < L) :
    (m + 1) % L = if m % L + 1 < L then m % L + 1 else 0 := by
  have hd := Nat.mod_add_div m L
  have e : m + 1 = (m % L + 1) + L * (m / L) := by omega
  have hlt := Nat.mod_lt m hL
  rw [e, Nat.add_mul_mod_self_left]
  split_ifs with h
  · exact Nat.mod_eq_of_lt h
  · have : m % L + 1 = L := by omega
    rw [this, Nat.mod_self]

/-- C11 (Corollary 11, combinatorial part): in a finite `g`-orbit of minimal length `L` that
contains `τ t`, the maps `τ` and `windmill` have exactly two fixed points between them. -/
theorem C11_count (n : ℤ) (hn : ∀ k : ℤ, k ^ 2 ≠ n) (h4 : n % 4 = 1) (t : ℤ × ℤ × ℤ)
    (ht : InS n t) (L : ℕ) (hL : 0 < L) (hper : g^[L] t = t)
    (hmin : ∀ k, k < L → 0 < k → g^[k] t ≠ t) (m : ℕ) (hm : g^[m] t = tau t) :
    ((Finset.range L).filter (fun j => tau (g^[j] t) = g^[j] t)).card +
      ((Finset.range L).filter (fun j => windmill (g^[j] t) = g^[j] t)).card = 2 := by
  obtain ⟨L', rfl⟩ : ∃ L', L = L' + 1 := ⟨L - 1, by omega⟩
  have e1 : ∀ j : ℕ, (tau (g^[j] t) = g^[j] t) ↔ (2 * j) % (L' + 1) = m % (L' + 1) := by
    intro j
    rw [C11_tau n hn h4 t ht L' m hper hm j,
      g_iter_eq_iff n hn h4 t ht (L' + 1) hL hper hmin (m + L' * j) j]
    exact cong_aux L' m j 0
  have e2 : ∀ j : ℕ, (windmill (g^[j] t) = g^[j] t) ↔
      (2 * j) % (L' + 1) = (m + 1) % (L' + 1) := by
    intro j
    rw [C11_windmill n hn h4 t ht L' m hper hm j,
      g_iter_eq_iff n hn h4 t ht (L' + 1) hL hper hmin (m + L' * j + 1) j]
    exact cong_aux L' m j 1
  have f1 : (Finset.range (L' + 1)).filter (fun j => tau (g^[j] t) = g^[j] t) =
      (Finset.range (L' + 1)).filter (fun j => (2 * j) % (L' + 1) = m % (L' + 1)) :=
    Finset.filter_congr (fun j _ => e1 j)
  have f2 : (Finset.range (L' + 1)).filter (fun j => windmill (g^[j] t) = g^[j] t) =
      (Finset.range (L' + 1)).filter (fun j => (2 * j) % (L' + 1) = (m + 1) % (L' + 1)) :=
    Finset.filter_congr (fun j _ => e2 j)
  have hr := Nat.mod_lt m hL
  have hr' := Nat.mod_lt (m + 1) hL
  rw [f1, f2, card_sol (L' + 1) (m % (L' + 1)) hL hr,
    card_sol (L' + 1) ((m + 1) % (L' + 1)) hL hr', succ_mod m (L' + 1) hL]
  split_ifs <;> omega

/-! ### D: kernel-checked computations (`decide +kernel`) -/

/-- Computable enumeration of `S(n)`: `x` odd with `x ^ 2 < n`, and the factorisations
`y * z = (n - x ^ 2) / 4`. -/
def sEnum (n : ℕ) : List (ℤ × ℤ × ℤ) :=
  (List.range n).flatMap fun x =>
    if x % 2 = 1 ∧ x * x < n then
      (List.range' 1 ((n - x * x) / 4)).filterMap fun y =>
        if ((n - x * x) / 4) % y = 0 then
          some ((x : ℤ), (y : ℤ), (((n - x * x) / 4 / y : ℕ) : ℤ))
        else none
    else []

/-- The list `t, g t, …, g ^ (L - 1) t` of the orbit of `t`. -/
def orb (t : ℤ × ℤ × ℤ) (L : ℕ) : List (ℤ × ℤ × ℤ) := (List.range L).map fun k => g^[k] t

/-- The `g`-orbit of `t` has length exactly `L`. -/
def IsOrbit (t : ℤ × ℤ × ℤ) (L : ℕ) : Prop :=
  g^[L] t = t ∧ ∀ k, k < L → 0 < k → g^[k] t ≠ t

instance (t : ℤ × ℤ × ℤ) (L : ℕ) : Decidable (IsOrbit t L) := by
  unfold IsOrbit; infer_instance

/-- D1: `S(229)` has 29 points and splits into `g`-orbits of lengths 15, 7, 7. -/
theorem D1_229 :
    (sEnum 229).length = 29 ∧
    IsOrbit ((1 : ℤ), (1 : ℤ), (57 : ℤ)) 15 ∧
    IsOrbit ((1 : ℤ), (3 : ℤ), (19 : ℤ)) 7 ∧
    IsOrbit ((1 : ℤ), (19 : ℤ), (3 : ℤ)) 7 ∧
    (orb ((1 : ℤ), (1 : ℤ), (57 : ℤ)) 15 ++ orb ((1 : ℤ), (3 : ℤ), (19 : ℤ)) 7 ++
      orb ((1 : ℤ), (19 : ℤ), (3 : ℤ)) 7).Nodup ∧
    (orb ((1 : ℤ), (1 : ℤ), (57 : ℤ)) 15 ++ orb ((1 : ℤ), (3 : ℤ), (19 : ℤ)) 7 ++
      orb ((1 : ℤ), (19 : ℤ), (3 : ℤ)) 7).Perm (sEnum 229) := by
  decide +kernel

/-- D2: `S(21)` is a single orbit of 4 points
`(1, 1, 5) → (3, 1, 3) → (3, 3, 1) → (1, 5, 1) → (1, 1, 5)`. -/
theorem D2_21_orbit :
    g ((1 : ℤ), (1 : ℤ), (5 : ℤ)) = (3, 1, 3) ∧ g ((3 : ℤ), (1 : ℤ), (3 : ℤ)) = (3, 3, 1) ∧
    g ((3 : ℤ), (3 : ℤ), (1 : ℤ)) = (1, 5, 1) ∧ g ((1 : ℤ), (5 : ℤ), (1 : ℤ)) = (1, 1, 5) ∧
    IsOrbit ((1 : ℤ), (1 : ℤ), (5 : ℤ)) 4 ∧
    (sEnum 21).Perm [((1 : ℤ), (1 : ℤ), (5 : ℤ)), (3, 1, 3), (3, 3, 1), (1, 5, 1)] := by
  decide +kernel

/-- D2: the form `[3, 3, -1] = toForm (3, 3, 1)` (discriminant 21) does not represent `1`. -/
theorem D2_form_ne_one : ∀ u v : ℤ, eval (3, 3, -1) u v ≠ 1 := by
  intro u v h
  simp only [eval] at h
  have hv : v % 3 = 0 ∨ v % 3 = 1 ∨ v % 3 = 2 := by omega
  obtain ⟨q, hq⟩ : ∃ q, v = 3 * q + v % 3 := ⟨v / 3, by omega⟩
  rcases hv with h0 | h1 | h2
  · rw [h0] at hq; subst hq; ring_nf at h; omega
  · rw [h1] at hq; subst hq; ring_nf at h; omega
  · rw [h2] at hq; subst hq; ring_nf at h; omega

theorem D2_form_val : eval ((3 : ℤ), (3 : ℤ), (-1 : ℤ)) 0 1 = -1 := by
  norm_num [eval]

theorem D2_toForm : toForm ((3 : ℤ), (3 : ℤ), (1 : ℤ)) = (3, 3, -1) := rfl

/-! ### E: `sEnum n` characterises `S(n)` (hypothesis: `n % 4 = 1`) -/

/-- The row of `sEnum n` corresponding to `x`. -/
def sRow (n x : ℕ) : List (ℤ × ℤ × ℤ) :=
  if x % 2 = 1 ∧ x * x < n then
    (List.range' 1 ((n - x * x) / 4)).filterMap fun y =>
      if ((n - x * x) / 4) % y = 0 then
        some ((x : ℤ), (y : ℤ), (((n - x * x) / 4 / y : ℕ) : ℤ))
      else none
  else []

lemma sEnum_eq (n : ℕ) : sEnum n = (List.range n).flatMap (sRow n) := rfl

lemma sRow_mem (n x : ℕ) (z : ℤ × ℤ × ℤ) :
    z ∈ sRow n x ↔ x % 2 = 1 ∧ x * x < n ∧
      ∃ y : ℕ, (1 ≤ y ∧ y < 1 + (n - x * x) / 4) ∧ ((n - x * x) / 4) % y = 0 ∧
        z = ((x : ℤ), (y : ℤ), (((n - x * x) / 4 / y : ℕ) : ℤ)) := by
  unfold sRow
  by_cases hc : x % 2 = 1 ∧ x * x < n
  · rw [ite_eq_left hc, List.mem_filterMap]
    constructor
    · rintro ⟨y, hy, h⟩
      rw [List.mem_range'_1] at hy
      by_cases hd : ((n - x * x) / 4) % y = 0
      · rw [ite_eq_left hd] at h
        exact ⟨hc.1, hc.2, y, hy, hd, (Option.some.inj h).symm⟩
      · rw [ite_eq_right hd] at h
        exact absurd h (by simp)
    · rintro ⟨_, _, y, hy, hd, rfl⟩
      exact ⟨y, List.mem_range'_1.2 hy, by rw [ite_eq_left hd]⟩
  · rw [ite_eq_right hc]
    simp only [List.not_mem_nil, false_iff]
    intro h
    exact hc ⟨h.1, h.2.1⟩

lemma sRow_fst (n x : ℕ) (z : ℤ × ℤ × ℤ) (h : z ∈ sRow n x) : z.1 = (x : ℤ) := by
  obtain ⟨_, _, y, _, _, rfl⟩ := (sRow_mem n x z).1 h
  rfl

lemma sq_odd (x : ℕ) (h : x % 2 = 1) : (x * x) % 4 = 1 := by
  obtain ⟨k, rfl⟩ : ∃ k, x = 2 * k + 1 := ⟨x / 2, by omega⟩
  have : (2 * k + 1) * (2 * k + 1) = 4 * (k * k + k) + 1 := by ring
  rw [this]; omega

/-- E: for `n ≡ 1 (mod 4)`, `sEnum n` is exactly `S(n)`. -/
theorem sEnum_spec (n : ℕ) (h4 : n % 4 = 1) (t : ℤ × ℤ × ℤ) :
    t ∈ sEnum n ↔ InS (n : ℤ) t := by
  rw [sEnum_eq, List.mem_flatMap]
  constructor
  · rintro ⟨x, -, hz⟩
    rw [sRow_mem] at hz
    obtain ⟨hx2, hxn, y, ⟨hy1, hy2⟩, hd, rfl⟩ := hz
    have hsq := sq_odd x hx2
    have hyw : y * ((n - x * x) / 4 / y) = (n - x * x) / 4 :=
      Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero hd)
    have hpos : 0 < (n - x * x) / 4 / y := Nat.div_pos (by omega) (by omega)
    have hxe : x * x + 4 * (y * ((n - x * x) / 4 / y)) = n := by rw [hyw]; omega
    generalize (n - x * x) / 4 / y = q at hpos hxe ⊢
    refine ⟨?_, ?_, ?_, ?_⟩
    · show (0 : ℤ) < (x : ℤ)
      exact_mod_cast (by omega : 0 < x)
    · show (0 : ℤ) < (y : ℤ)
      exact_mod_cast (by omega : 0 < y)
    · show (0 : ℤ) < (q : ℤ)
      exact_mod_cast hpos
    show ((x : ℤ)) ^ 2 + 4 * (y : ℤ) * (q : ℤ) = n
    have := congrArg (Nat.cast : ℕ → ℤ) hxe
    push_cast at this
    linear_combination this
  · intro h
    obtain ⟨a, b, c⟩ := t
    obtain ⟨ha, hb, hc, he⟩ := h
    simp only at ha hb hc he
    obtain ⟨x, rfl⟩ := Int.eq_ofNat_of_zero_le ha.le
    obtain ⟨y, rfl⟩ := Int.eq_ofNat_of_zero_le hb.le
    obtain ⟨z, rfl⟩ := Int.eq_ofNat_of_zero_le hc.le
    have hx : 0 < x := by exact_mod_cast ha
    have hy : 0 < y := by exact_mod_cast hb
    have hz : 0 < z := by exact_mod_cast hc
    have hn : x * x + 4 * (y * z) = n := by
      have : ((x * x + 4 * (y * z) : ℕ) : ℤ) = n := by
        push_cast; linear_combination he
      exact_mod_cast this
    have h1 := Nat.le_mul_self x
    have h2 : 0 < y * z := Nat.mul_pos hy hz
    have hodd : x % 2 = 1 := by
      by_contra hne
      obtain ⟨k, hk⟩ : ∃ k, x = 2 * k := ⟨x / 2, by omega⟩
      subst hk
      have e : 2 * k * (2 * k) = 4 * (k * k) := by ring
      rw [e] at hn
      omega
    have hw : (n - x * x) / 4 = y * z := by omega
    refine ⟨x, List.mem_range.2 (by omega), ?_⟩
    rw [sRow_mem]
    refine ⟨hodd, by omega, y, ⟨by omega, ?_⟩, ?_, ?_⟩
    · rw [hw]; have := Nat.le_mul_of_pos_right y hz; omega
    · rw [hw]; exact Nat.mul_mod_right y z
    · rw [hw, Nat.mul_div_cancel_left z hy]

theorem sEnum_nodup (n : ℕ) : (sEnum n).Nodup := by
  rw [sEnum_eq, List.nodup_flatMap]
  constructor
  · intro x _
    unfold sRow
    split_ifs
    · apply List.Nodup.filterMap _ List.nodup_range'
      intro y y' z hz hz'
      have key : ∀ y0 : ℕ, z ∈ (if ((n - x * x) / 4) % y0 = 0 then
          some ((x : ℤ), (y0 : ℤ), (((n - x * x) / 4 / y0 : ℕ) : ℤ)) else none) →
          (y0 : ℤ) = z.2.1 := by
        intro y0 h
        split_ifs at h
        · rw [Option.mem_def, Option.some.injEq] at h
          rw [← h]
        · simp at h
      exact_mod_cast (key y hz).trans (key y' hz').symm
    · exact List.nodup_nil
  · exact List.Pairwise.imp (fun {a b} hne z h1 h2 => by
      have e1 := sRow_fst n a z h1
      have e2 := sRow_fst n b z h2
      exact hne (by exact_mod_cast e1.symm.trans e2)) (List.nodup_range)

/-- `S(n)` as a `Finset`, with the cardinality of the enumeration. -/
theorem sEnum_finset (n : ℕ) (h4 : n % 4 = 1) :
    ∃ s : Finset (ℤ × ℤ × ℤ), (∀ t, t ∈ s ↔ InS (n : ℤ) t) ∧ s.card = (sEnum n).length :=
  ⟨(sEnum n).toFinset, fun t => by rw [List.mem_toFinset]; exact sEnum_spec n h4 t,
    List.toFinset_card_of_nodup (sEnum_nodup n)⟩

lemma sEnum_of_InS (n : ℕ) (h4 : n % 4 = 1) (N : ℤ) (hN : (n : ℤ) = N) (t : ℤ × ℤ × ℤ)
    (h : InS N t) : t ∈ sEnum n := by
  subst hN; exact (sEnum_spec n h4 t).2 h

/-- D1 on `InS`: every `t ∈ S(229)` lies in one of the three orbits. -/
theorem D1_229_S : ∀ t, InS 229 t → t ∈ orb ((1 : ℤ), (1 : ℤ), (57 : ℤ)) 15 ∨
    t ∈ orb ((1 : ℤ), (3 : ℤ), (19 : ℤ)) 7 ∨ t ∈ orb ((1 : ℤ), (19 : ℤ), (3 : ℤ)) 7 := by
  intro t h
  have hm := sEnum_of_InS 229 (by norm_num) 229 (by norm_num) t h
  have hp := D1_229.2.2.2.2.2
  have := hp.mem_iff.2 hm
  simp only [List.mem_append] at this
  rcases this with (h | h) | h
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr h)

theorem D1_229_card : ∃ s : Finset (ℤ × ℤ × ℤ), (∀ t, t ∈ s ↔ InS 229 t) ∧ s.card = 29 := by
  obtain ⟨s, hs, hc⟩ := sEnum_finset 229 (by norm_num)
  exact ⟨s, fun t => by simpa using hs t, by rw [hc]; exact D1_229.1⟩

lemma orb21 : orb ((1 : ℤ), (1 : ℤ), (5 : ℤ)) 4 =
    [((1 : ℤ), (1 : ℤ), (5 : ℤ)), (3, 1, 3), (3, 3, 1), (1, 5, 1)] := by
  decide +kernel

theorem D2_21_S : ∀ t, InS 21 t → t ∈ orb ((1 : ℤ), (1 : ℤ), (5 : ℤ)) 4 := by
  intro t h
  have hm := sEnum_of_InS 21 (by norm_num) 21 (by norm_num) t h
  have hp := D2_21_orbit.2.2.2.2.2
  rw [orb21]
  exact hp.mem_iff.1 hm

theorem D2_21_card : ∃ s : Finset (ℤ × ℤ × ℤ), (∀ t, t ∈ s ↔ InS 21 t) ∧ s.card = 4 := by
  obtain ⟨s, hs, hc⟩ := sEnum_finset 21 (by norm_num)
  refine ⟨s, fun t => by simpa using hs t, ?_⟩
  rw [hc, (D2_21_orbit.2.2.2.2.2).length_eq]
  rfl

/-- D3 (Table 2): orbit lengths for `257` and `401`. -/
theorem D3_257 :
    (sEnum 257).length = 39 ∧
    IsOrbit ((1 : ℤ), (1 : ℤ), (64 : ℤ)) 17 ∧
    IsOrbit ((1 : ℤ), (2 : ℤ), (32 : ℤ)) 11 ∧
    IsOrbit ((1 : ℤ), (4 : ℤ), (16 : ℤ)) 11 ∧
    (orb ((1 : ℤ), (1 : ℤ), (64 : ℤ)) 17 ++ orb ((1 : ℤ), (2 : ℤ), (32 : ℤ)) 11 ++
      orb ((1 : ℤ), (4 : ℤ), (16 : ℤ)) 11).Nodup ∧
    (orb ((1 : ℤ), (1 : ℤ), (64 : ℤ)) 17 ++ orb ((1 : ℤ), (2 : ℤ), (32 : ℤ)) 11 ++
      orb ((1 : ℤ), (4 : ℤ), (16 : ℤ)) 11).Perm (sEnum 257) := by
  decide +kernel

theorem D3_401 :
    (sEnum 401).length = 65 ∧
    IsOrbit ((1 : ℤ), (1 : ℤ), (100 : ℤ)) 21 ∧
    IsOrbit ((1 : ℤ), (2 : ℤ), (50 : ℤ)) 13 ∧
    IsOrbit ((1 : ℤ), (5 : ℤ), (20 : ℤ)) 13 ∧
    IsOrbit ((1 : ℤ), (4 : ℤ), (25 : ℤ)) 9 ∧
    IsOrbit ((1 : ℤ), (25 : ℤ), (4 : ℤ)) 9 ∧
    (orb ((1 : ℤ), (1 : ℤ), (100 : ℤ)) 21 ++ orb ((1 : ℤ), (2 : ℤ), (50 : ℤ)) 13 ++
      orb ((1 : ℤ), (5 : ℤ), (20 : ℤ)) 13 ++ orb ((1 : ℤ), (4 : ℤ), (25 : ℤ)) 9 ++
      orb ((1 : ℤ), (25 : ℤ), (4 : ℤ)) 9).Nodup ∧
    (orb ((1 : ℤ), (1 : ℤ), (100 : ℤ)) 21 ++ orb ((1 : ℤ), (2 : ℤ), (50 : ℤ)) 13 ++
      orb ((1 : ℤ), (5 : ℤ), (20 : ℤ)) 13 ++ orb ((1 : ℤ), (4 : ℤ), (25 : ℤ)) 9 ++
      orb ((1 : ℤ), (25 : ℤ), (4 : ℤ)) 9).Perm (sEnum 401) := by
  decide +kernel

end WindmillFarey
