(** OpenAI (2026), Lemma 6.2. The price of the higher moment. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets functions reals constructive_ereal ereal topology ring lra.
From Federer Require Import MeasureUP MeasureBasic MeasureAlmostUP MeasureAlmostBasic
  MeasureIntegralUP MeasureIntegralComparison PartialFunctionUP PartialExtendedOrderLoci
  SummableRealFunctionUP SummableRealArithmetic StieltjesDistributionFunction
  RealExponentialUP RealExponentialSealed RealExponentialLaws
  FlatExponentialPowerBound RealPower RealPowerExponentOrder RealPowerNaturalHausdorff.
From OpenAI2026aer Require Import IntegralCauchy FluxMomentScale.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section FluxMomentPrice.
Variable R : realType.

Local Notation pow := (@real_power R).

(** Source for [aer_flux_moment_price]: blueprint eq:pk:moment-dilation
    and eq:pk:flux-moments. Measure both the mass and the
    volume in units of X. Take B large enough to absorb the
    Gaussian bound, the bound on the entries and the volume
    of the comparison ball. *)
Theorem aer_flux_moment_price (B p a z D r c v w X Y : R) :
    8 <= B -> 0 < p <= 3 -> 0 <= z -> 0 < X -> 0 <= c -> c <= B/X ->
    0 <= a -> a <= B* z -> 0 <= v -> v <= B* X ->
    0 <= D -> 0 <= r -> D* r <= B* z -> w <= pow r p* Y ->
    0 <= Y -> Y <= B* X ->
    c* pow 2 p*(pow a p* v+pow D p* w) <= B^+7* pow z p.
Proof.
move=> size range zn xp cn price an entry vn volume dn rn cap moment yn vol.
have b1 := le_trans (ler1n R 8) size.
have bn := le_trans ler01 b1.
have u := aer_flux_cubic_bound b1 range an zn entry.
have nn := le_trans (real_power_nonnegative _ _) u.
have first := le_trans (ler_wpM2r vn u) (ler_wpM2l nn volume).
have second := aer_flux_moment_distance b1 range zn dn rn cap moment yn vol.
have two : pow 2 p <= B.
  apply: le_trans (real_power_exponent_order_above_one (ler1n R 2) (andP range).2) _.
  rewrite (@real_power_natural_exponent R 2 3 (ler0n R 2)).
  by rewrite -natrX.
have coeff := le_trans (ler_wpM2l cn two) (ler_wpM2r bn price).
have sn := mulr_ge0 nn (mulr_ge0 bn (ltW xp)).
apply: le_trans (ler_wpM2l (mulr_ge0 cn (real_power_nonnegative _ _))
  (lerD first second)) _.
apply: le_trans (ler_wpM2r (addr_ge0 sn sn) coeff) _.
rewrite (_ : B/X* B*(B^+3* pow z p*(B* X)+B^+3* pow z p*(B* X)) =
  2*(B^+6* pow z p)); last by field; exact (lt0r_neq0 xp).
rewrite [B^+7]exprS -mulrA.
exact (ler_wpM2r (mulr_ge0 (exprn_ge0 6 bn) (real_power_nonnegative _ _))
  (le_trans (ltac:(by rewrite ler_nat) : (2:R) <= 8) size)).
Qed.
End FluxMomentPrice.
