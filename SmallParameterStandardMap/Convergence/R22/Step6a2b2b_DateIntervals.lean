module

public import Mathlib.Algebra.Order.Ring.Int
public import Mathlib.Order.Interval.Set.Basic

@[expose] public section

/-!
# Integer intervals on the two sides of a peak

The end of a segment can move by a bounded number of dates. A point on
the extended segment reaches the original one by a short leg on which
the same one-step bounds hold. These arguments are independent of the
curve and apply in both orientations.
-/

namespace SmallParameterStandardMap.R22.Step6

namespace Dates

variable {a b x y p q t : ℤ} {K : ℕ}

/-- The segment with endpoints x and y stays inside every interval
containing both endpoints. -/
lemma between (hx : min a b ≤ x ∧ x ≤ max a b) (hy : min a b ≤ y ∧ y ≤ max a b)
    (ht : min x y ≤ t ∧ t ≤ max x y) : min a b ≤ t ∧ t ≤ max a b :=
  ⟨(le_min hx.1 hy.1).trans ht.1, ht.2.trans (max_le hx.2 hy.2)⟩

lemma shorter (ht : min p q ≤ t ∧ t ≤ max p q) : (t - q).natAbs ≤ (p - q).natAbs := by
  rcases le_total p q with h | h
  · rw [min_eq_left h, max_eq_right h] at ht
    omega
  · rw [min_eq_right h, max_eq_left h] at ht
    omega

private lemma step_out {B : ℕ} (ha : (a - q).natAbs ≤ B) (ht : B < (t - q).natAbs) :
    ∃ s : ℤ, (min a t ≤ s ∧ s ≤ max a t) ∧ (s - q).natAbs = B := by
  rcases le_total q t with h | h
  · refine ⟨q + B, ⟨(min_le_left ..).trans ?_, le_trans ?_ (le_max_right ..)⟩, ?_⟩
    · omega
    · omega
    · rw [add_sub_cancel_left, Int.natAbs_natCast]
  · refine ⟨q - B, ⟨(min_le_right ..).trans ?_, le_trans ?_ (le_max_left ..)⟩, ?_⟩
    · omega
    · omega
    · rw [sub_right_comm, sub_self, zero_sub, Int.natAbs_neg, Int.natAbs_natCast]

/-- A segment covered by the K-neighbourhoods of p and q cannot get
far from q without bringing p close to q as well. Look at the first
integer distance B beyond the q-neighbourhood. -/
lemma covered {B : ℕ} (hK : K < B) (ha : (a - q).natAbs ≤ B)
    (hmin : ∀ s : ℤ, min a b ≤ s → s ≤ max a b →
        min (s - p).natAbs (s - q).natAbs ≤ K)
    (ht : min a b ≤ t ∧ t ≤ max a b) (ht' : min p q ≤ t ∧ t ≤ max p q) :
    (t - q).natAbs ≤ K + B := by
  rcases le_or_gt (t - q).natAbs B with h | h
  · exact h.trans (Nat.le_add_left ..)
  obtain ⟨s,hs,hB⟩ := step_out ha h
  have hs' := between ⟨min_le_left .., le_max_left ..⟩ ht hs
  have hp := (min_le_iff.mp (hmin s hs'.1 hs'.2)).resolve_right (hB.symm ▸ hK).not_ge
  refine (shorter ht').trans ?_
  calc (p - q).natAbs = (p - s + (s - q)).natAbs := by rw [sub_add_sub_cancel]
    _ ≤ (p - s).natAbs + (s - q).natAbs := Int.natAbs_add_le ..
    _ ≤ K + B := by rw [← Int.natAbs_neg (p - s), neg_sub, hB]; exact Nat.add_le_add_right hp _

/-- Split an unoriented segment at a third point. -/
lemma split_at (z : ℤ) (ht : min a b ≤ t ∧ t ≤ max a b) :
    (min z a ≤ t ∧ t ≤ max z a) ∨ (min z b ≤ t ∧ t ≤ max z b) := by
  rcases le_total z t with hz | hz
  · rcases le_max_iff.mp ht.2 with h | h
    · exact .inl ⟨(min_le_left ..).trans hz, h.trans (le_max_right ..)⟩
    · exact .inr ⟨(min_le_left ..).trans hz, h.trans (le_max_right ..)⟩
  · rcases min_le_iff.mp ht.1 with h | h
    · exact .inl ⟨(min_le_right ..).trans h, hz.trans (le_max_left ..)⟩
    · exact .inr ⟨(min_le_right ..).trans h, hz.trans (le_max_left ..)⟩

lemma widen (z : ℤ) (ht : min q 0 ≤ t ∧ t ≤ max q 0) :
    min (min 0 z) q ≤ t ∧ t ≤ max (max 0 z) q :=
  ⟨(le_min (min_le_right ..) ((min_le_left ..).trans (min_le_left ..))).trans ht.1,
    ht.2.trans (max_le (le_max_right ..) ((le_max_left ..).trans (le_max_left ..)))⟩

/-- The dates on the Q side, with either orientation. -/
structure Side (p q a z : ℤ) : Prop where
  center : min p q ≤ 0 ∧ 0 ≤ max p q
  peak : min q 0 ≤ z ∧ z ≤ max q 0
  split : min q 0 ≤ a ∧ a ≤ max q 0
  via : ∀ s, min q a ≤ s → s ≤ max q a → min z s ≤ a ∧ a ≤ max z s

lemma side {z : ℤ} (h : (p < 0 ∧ 0 < z ∧ z < a ∧ a < q) ∨
    (q < a ∧ a < z ∧ z < 0 ∧ 0 < p)) : Side p q a z := by
  rcases h with ⟨hp, hz, ha, hq⟩ | ⟨hq, ha, hz, hp⟩
  · have za := ha.le
    have aq := hq.le
    exact ⟨⟨(min_le_left ..).trans hp.le, (hz.le.trans (za.trans aq)).trans (le_max_right ..)⟩,
      ⟨(min_le_right ..).trans hz.le, (za.trans aq).trans (le_max_left ..)⟩,
      ⟨(min_le_right ..).trans (hz.le.trans za), aq.trans (le_max_left ..)⟩,
      fun s hs _ => ⟨(min_le_left ..).trans za,
        ((le_min aq le_rfl).trans hs).trans (le_max_right ..)⟩⟩
  · have az := ha.le
    have qa := hq.le
    exact ⟨⟨(min_le_right ..).trans (qa.trans (az.trans hz.le)), hp.le.trans (le_max_left ..)⟩,
      ⟨(min_le_left ..).trans (qa.trans az), hz.le.trans (le_max_right ..)⟩,
      ⟨(min_le_left ..).trans qa, (az.trans hz.le).trans (le_max_right ..)⟩,
      fun s _ hs => ⟨(min_le_right ..).trans (hs.trans (max_le qa le_rfl)),
        az.trans (le_max_left ..)⟩⟩

lemma Side.full {z : ℤ} (h : Side p q a z) (ht : min q 0 ≤ t ∧ t ≤ max q 0) :
    min p q ≤ t ∧ t ≤ max p q :=
  between ⟨min_le_right .., le_max_right ..⟩ h.center ht

lemma Side.inside {z : ℤ} (h : Side p q a z) (ht : min q a ≤ t ∧ t ≤ max q a) :
    min q 0 ≤ t ∧ t ≤ max q 0 :=
  between ⟨min_le_left .., le_max_left ..⟩ h.split ht

/-- The steps from x to a satisfy P and number at most K. -/
structure Leg (P : ℤ → Prop) (K : ℕ) (x a : ℤ) : Prop where
  dist : (x - a).natAbs ≤ K
  steps : ∀ t, min x a ≤ t → t < max x a → P t

variable {P : ℤ → Prop}

lemma Leg.refl (x : ℤ) : Leg P K x x := by
  refine ⟨by simp, fun t ht ht' => ?_⟩
  rw [min_self] at ht
  rw [max_self] at ht'
  exact (ht'.not_ge ht).elim

lemma Leg.symm (h : Leg P K x a) : Leg P K a x := by
  constructor
  · rw [← Int.natAbs_neg, neg_sub]
    exact h.dist
  · rw [min_comm, max_comm]
    exact h.steps

lemma Leg.near (h : -(K : ℤ) ≤ a - x ∧ a - x ≤ (K : ℤ))
    (hp : ∀ s, (s - a).natAbs ≤ K → P s) : Leg P K x a := by
  have hd : (x - a).natAbs ≤ K := by omega
  exact ⟨hd, fun s hs hs' => hp s ((shorter ⟨hs, hs'.le⟩).trans hd)⟩

lemma Leg.sub (h : Leg P K x a) (ht : min x a ≤ t ∧ t ≤ max x a) : Leg P K t a :=
  ⟨(shorter ht).trans h.dist, fun s hs hs' => h.steps s
    ((le_min ht.1 (min_le_right ..)).trans hs)
    (hs'.trans_le (max_le ht.2 (le_max_right ..)))⟩

/-- Connect a point on the enlarged segment to the original segment
by at most K controlled steps, using one of the two end segments. -/
lemma project (hx : Leg P K x a) (hy : Leg P K y b)
    (ht : min (min x a) (min y b) ≤ t ∧ t ≤ max (max x a) (max y b)) :
    ∃ u, (min a b ≤ u ∧ u ≤ max a b) ∧ Leg P K t u := by
  by_cases h : min a b ≤ t ∧ t ≤ max a b
  · exact ⟨t, h, .refl t⟩
  suffices (min x a ≤ t ∧ t ≤ max x a) ∨ (min y b ≤ t ∧ t ≤ max y b) by
    rcases this with h | h
    · exact ⟨a, ⟨min_le_left .., le_max_left ..⟩, hx.sub h⟩
    · exact ⟨b, ⟨min_le_right .., le_max_right ..⟩, hy.sub h⟩
  rcases lt_or_ge t (min a b) with h₁ | h₁
  · rcases min_le_iff.mp ht.1 with h₂ | h₂
    · exact .inl ⟨h₂, h₁.le.trans ((min_le_left ..).trans (le_max_right ..))⟩
    · exact .inr ⟨h₂, h₁.le.trans ((min_le_right ..).trans (le_max_right ..))⟩
  · have h₂ : max a b ≤ t := (lt_of_not_ge (fun h₂ => h ⟨h₁, h₂⟩)).le
    rcases le_max_iff.mp ht.2 with h₃ | h₃
    · exact .inl ⟨(min_le_right ..).trans ((le_max_left ..).trans h₂), h₃⟩
    · exact .inr ⟨(min_le_right ..).trans ((le_max_right ..).trans h₂), h₃⟩

end Dates

end SmallParameterStandardMap.R22.Step6
