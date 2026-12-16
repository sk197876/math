(** OpenAI (2026), Lemma 6.2. One choice of threshold for the whole band. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets functions reals constructive_ereal ereal topology ring lra.
From Federer Require Import MeasureUP MeasureBasic MeasureAlmostUP MeasureAlmostBasic
  MeasureIntegralUP MeasureIntegralComparison PartialFunctionUP PartialExtendedOrderLoci
  SummableRealFunctionUP SummableRealArithmetic StieltjesDistributionFunction
  RealExponentialUP RealExponentialSealed RealExponentialLaws
  FlatExponentialPowerBound RealPower.
From OpenAI2026aer Require Import IntegralCauchy FluxWindow.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section FluxWindowRange.
Variable R : realType.

Local Notation pow := (@real_power R).
Local Notation E := (@RealExponential.exponential R).
Local Notation Lg := (@RealExponential.logarithm R).
Local Notation laws := (@RealExponential.laws R).

(** Source for [aer_flux_tiny]: blueprint eq:pk:bad-mass.
    The exponential of the level absorbs a prescribed
    power of L. The level may be anywhere in the band. *)
Lemma aer_flux_tiny (L a : R) (n : nat) :
    0 < L -> 4* n%:R <= Lg L -> L <= a ->
    E (-a) <= (L^+n)^-1.
Proof.
move=> lp large cap.
have np := ler0n R n.
have ln : 0 <= Lg L by lra.
have step : n%:R* Lg L <= L.
  have hi := @real_exponential_power_lower R 2 (Lg L) isT ln.
  rewrite (real_exponential_logarithm laws lp) in hi.
  have lo := ler_wpM2r ln large.
  apply: le_trans _ hi.
  by rewrite expr2; lra.
rewrite -[L in (L^+n)^-1](real_exponential_logarithm laws lp)
  -real_exponential_natural_multiple -real_exponential_negative_inverse.
by rewrite real_exponential_order lerN2; exact (le_trans step cap).
Qed.

(** Source for [aer_flux_window_range]: blueprint pk:reverse.
    Choose the threshold jointly for the radius and the
    exceptional part. The exponent eps may be fixed after
    the two integral exponents n and j have been chosen. *)
Theorem aer_flux_window_range (A C eps : R) (n j : nat) :
    0 < A -> 0 < eps <= 1 -> (0 < n)%N ->
    exists b, 1 < b /\ forall B, b <= B ->
    let L := pow B eps in
    let M := aer_flux_window L in
    [ /\ 1 < L <= B, C <= L, 1 <= M, (A* M)^+n <= L &
      forall a, B <= a -> E (-a) <= (L^+j)^-1 ].
Proof.
move=> ap /andP[ep e1] np.
pose u := Num.max 1 (Num.max C (Num.max (80*(n%:R* A)^+2) (4* j%:R))).
have /andP[u1 /andP[uc /andP[ua uj]]] :
    (1 <= u) && ((C <= u) && ((80*(n%:R* A)^+2 <= u) && (4* j%:R <= u))).
  by have h := lexx u; rewrite {1}/u !ge_max in h.
have up := lt_le_trans ltr01 u1.
have start : 1 < E (u/eps).
  by rewrite -{1}(real_exponential_zero laws) (real_exponential_strict_order laws)
    divr_gt0.
exists (E (u/eps)); split=> // B low L M.
have b1 := lt_le_trans start low.
have bp := lt_trans ltr01 b1.
have lp : 0 < L := real_power_strictly_positive eps bp.
have logb : 0 < Lg B.
  by rewrite -(real_exponential_strict_order laws)
    (real_exponential_zero laws) (real_exponential_logarithm laws bp).
have bound : u <= Lg L.
  rewrite /L (real_power_positive_base _ bp) (real_logarithm_exponential laws)
    mulrC -ler_pdivrMr //.
  by rewrite -real_exponential_order (real_exponential_logarithm laws bp).
have l1 : 1 < L.
  have positive := lt_le_trans up bound.
  by rewrite -(real_exponential_strict_order laws)
    (real_exponential_zero laws) (real_exponential_logarithm laws lp) in positive.
have cap : L <= B.
  rewrite /L (real_power_positive_base _ bp)
    -[B in _ <= B](real_exponential_logarithm laws bp) real_exponential_order.
  exact (ler_piMl (ltW logb) e1).
have [big _ _] := aer_flux_window_size lp (le_trans u1 bound).
split=> //.
- by rewrite l1 cap.
- by have := le_trans uc bound; have := real_logarithm_tangent lp; lra.
- exact (@aer_flux_window_power R L A n lp ap np (le_trans u1 bound) (le_trans ua bound)).
by move=> a ba; exact (@aer_flux_tiny L a j lp (le_trans uj bound) (le_trans cap ba)).
Qed.
End FluxWindowRange.
