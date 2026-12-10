import Mathlib.RingTheory.MvPolynomial.Ideal
import Mathlib.RingTheory.Regular.Flat
import Mathlib.RingTheory.KrullDimension.Regular
import Mathlib.Algebra.MvPolynomial.Monad

open RingTheory.Sequence
open scoped BigOperators Pointwise

def wishpool_target_prop : Prop :=
  ∀ (B : Type) [CommRing B] [IsNoetherianRing B] (J : Ideal B) (rs : List B),
    let cohenMacaulay : Prop :=
      ∀ q : Ideal B, ∀ hq : q.IsMaximal,
        letI := hq.isPrime
        let L := Localization.AtPrime q
        ∃ ys : List L, IsRegular L ys ∧ ringKrullDim L = ys.length
    let dSequence : Prop :=
      (∀ i : Fin rs.length, rs[i] ∉ Ideal.ofList (rs.eraseIdx i.val)) ∧
      (∀ i j : Fin rs.length, i ≤ j → ∀ z : B,
        z * (rs[i] * rs[j]) ∈ Ideal.ofList (rs.take i.val) ↔
        z * rs[j] ∈ Ideal.ofList (rs.take i.val))
    let symbolicPower (n : ℕ) : Ideal B :=
      ⨅ q : {q : Ideal B // q ∈ J.minimalPrimes},
        letI := Ideal.IsMinimalPrime.isPrime q.2
        let f := algebraMap B (Localization.AtPrime q.1)
        ((J ^ n).map f).comap f
    cohenMacaulay → 2 ≤ rs.length → J = Ideal.ofList rs →
    J.IsRadical → dSequence → IsRegular B (rs.take (rs.length - 1)) →
    (∃ n : ℕ, 2 ≤ n ∧ symbolicPower n = J ^ n) →
    ∀ n : ℕ, 1 ≤ n → symbolicPower n = J ^ n
