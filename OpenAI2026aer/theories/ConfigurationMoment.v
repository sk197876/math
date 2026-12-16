(** OpenAI (2026), Proposition 8.4, blueprint in:finish.
    The higher moment over a finite cover by configuration balls. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets reals constructive_ereal ereal topology ring lra.
From Federer Require Import RealPower RealPowerDivision RealPowerNaturalHausdorff
  RealPowerSuccessor RealPowerContinuity MeasureUP MeasureBasic MeasureIntegralUP SummableRealFunctionUP
  SummableRealArithmetic MeasureAlmostUP MeasureAlmostBasic MeasureRestriction
  LatticeL1ApproximationLaws RealTotalCharacteristicBounds CardinalProductCounterexample.

From Federer Require Import RestrictedIntegralIdentity MeasureSubsetIntegral.
From OpenAI2026aer Require Import MassLinear HeightLower ConfigurationSize ConfigurationPower
  ConfigurationSum.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section ConfigurationMoment.
Variables (R : realType) (X : choiceType) (mu : set X -> \bar R).
Hypothesis mm : is_measure mu.
Variables (n : nat) (p M K v H V : R).
Variables (D S : set X) (z : X -> R) (d : 'I_n -> X -> R).
Local Notation pow := (@real_power R).
Local Notation int a f b := (is_measure_integral a (real_total_integrand f) b%:E).
Local Notation cut := (aer_restricted_real D).
Local Notation big := (measure_restrict mu D).
Local Notation small := (measure_restrict mu S).
Local Notation entry := (Num.sqrt ((1+M)/v)+K).
Local Notation distpow := (fun x => \sum_(i < n) pow (d i x) p).
Local Notation high := (pow (2*entry*Num.sqrt H) (p-2)).
Local Notation cost := (pow (2*entry) (p-2)*M+pow 2 p*(n%:R*K)).

(** Source for [aer_configuration_moment]: blueprint in:finish,
    eq:in:highermoment. D denotes the larger tube, S the inner tube
    and V the mth power of the outer radius. Each distance function
    is extended by zero outside its configuration ball. *)
Theorem aer_configuration_moment (B G : R) :
  2 < p -> 0 <= M -> 0 <= K -> 0 < v -> 0 < H -> 0 < V ->
  measure_measurable mu D -> measure_measurable mu S -> S `<=` D ->
  (forall x, 0 <= z x) -> (forall i x, 0 <= d i x) ->
  int big (fun x => (z x)^+2) B -> B <= M*H*V ->
  int small (fun x => pow (z x) p) G ->
  (forall i, exists a : R, int mu (fun x => pow (d i x) p) a /\
    a <= K*pow H (p/2)*V) ->
  (forall x, S x -> exists (i : 'I_n) a, z x <= a+d i x /\
    ((v*V)%:E <= big [set y | (a <= z y+K*Num.sqrt H)%R])%E) ->
  G <= cost*pow H (p/2)*V.
Proof.
move=> p2 m0 k0 vp hp volume md ms sub z0 d0 second bound higher moments near.
have ep := addr_ge0 (sqrtr_ge0 ((1+M)/v)) k0.
have [Y [iy yc]] := @aer_integral_cover_sum R X mu mm n
  (fun i x => pow (d i x) p) _ moments.
have ext := (@restricted_integral_zero_extension_iff R X mu mm D _ _ md).1 second.
have ib := (@aer_restricted_integral R X D mu (fun x => (z x)^+2) B).1 ext.
have total := real_total_integral_add mm (real_total_integral_scale mm high ib)
  (real_total_integral_scale mm (pow 2 p) iy).
have nonneg x : 0 <= distpow x by apply: sumr_ge0=> i _; exact: real_power_nonnegative.
have step : G <= high*B + pow 2 p*Y.
  apply: (aer_restricted_minorant mm ms higher total).
  - move=> x sx; have [i witness] := near x sx.
    have hi := @aer_configuration_height R X big (measure_restrict_is_measure mm D)
      z v M H V B K (d i) x vp m0 hp volume second bound witness.
    have low : pow (d i x) p <= distpow x.
      rewrite (bigD1 i) //=; apply: ler_wpDr _ (lexx _).
      by apply: sumr_ge0=> j _; exact: real_power_nonnegative.
    rewrite /aer_restricted_real (asboolT (sub x sx)).
    exact (le_trans (aer_configuration_power p2 ep hp (z0 x) (d0 i x) hi)
      (lerD (lexx _) (ler_wpM2l (real_power_nonnegative 2 p) low))).
  move=> x _.
  have pos : 0 <= cut (fun x => (z x)^+2) x.
    by rewrite /aer_restricted_real; case: asboolP=> //; rewrite sqr_ge0.
  exact (addr_ge0 (mulr_ge0 (real_power_nonnegative _ _) pos)
    (mulr_ge0 (real_power_nonnegative _ _) (nonneg x))).
apply: (le_trans step (le_trans (lerD (ler_wpM2l (real_power_nonnegative _ _) bound)
  (ler_wpM2l (real_power_nonnegative _ _) yc)) _)).
have sc := aer_configuration_power_scale p2 ep hp.
rewrite [M*H*V]mulrAC [high*(_*H)]mulrCA sc.
by rewrite le_eqVlt; apply/orP; left; apply/eqP; ring.
Qed.

End ConfigurationMoment.
