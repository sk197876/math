(** OpenAI (2026), Lemma 6.2. The local higher moment of the multiplier. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets functions reals constructive_ereal ereal topology ring lra.
From Federer Require Import MeasureUP MeasureBasic MeasureAlmostUP MeasureAlmostBasic
  MeasureIntegralUP MeasureIntegralComparison PartialFunctionUP PartialExtendedOrderLoci
  SummableRealFunctionUP SummableRealArithmetic StieltjesDistributionFunction
  RealExponentialUP RealExponentialSealed RealExponentialLaws
  FlatExponentialPowerBound RealPower
  GrassmannAbbreviations EuclideanInnerProduct InnerMetric InnerNorm
  MeasureRestriction.
From OpenAI2026aer Require Import IntegralCauchy FluxMultiplier FluxMomentTerm FluxMomentPrice
  NormalList.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section FluxMoment.
Variable R : realType.

Variables (X : choiceType) (mu : set X -> \bar R).
Hypothesis mm : is_measure mu.
Local Notation int f a := (is_measure_integral mu (real_total_integrand f) a%:E).
Variables (j q : nat) (qp : (0 < q)%N).
Local Notation Z := (R_n R j).
Local Notation N := (inner_norm (@euclidean_inner_productP R j)).
Local Notation dist := (@aer_list_distance R j q qp).
Local Notation pow := (@real_power R).

(** Source for [aer_flux_moment]: blueprint eq:pk:moment-dilation
    and eq:pk:flux-moments. The function P dominates the
    weighted p-th power for every weight between zero and
    c on the ball A. Its integral uses only the mass and
    the distance moment on that ball. *)
Theorem aer_flux_moment (A : set X) (g : X -> Z) (u : 'I_q -> Z) (M : Z -> R)
    (B p a z D r c v w V Y : R) :
    8 <= B -> 0 < p <= 3 -> 0 <= z -> 0 < V -> 0 <= c -> c <= B/V ->
    0 <= a -> a <= B* z -> 0 <= v -> v <= B* V ->
    0 <= D -> 0 <= r -> D* r <= B* z -> w <= pow r p* Y ->
    0 <= Y -> Y <= B* V ->
    measure_measurable mu A -> mu A = v%:E ->
    is_measure_integral (measure_restrict mu A)
      (real_total_integrand (fun x => pow (dist u (g x)) p)) w%:E ->
    (forall x y, M x <= M y+D* N (x-y)) -> (forall i, M (u i) <= a) ->
    exists P h, [ /\ int P h, h <= B^+7* pow z p, forall x, 0 <= P x &
      forall x, A x -> 0 <= M (g x) ->
        forall G, 0 <= G <= c -> G* pow (M (g x)) p <= P x ].
Proof.
move=> size range zn vp cn price an entry vn volume dn rn cap moment yn vol
  ma value ip lip entries.
pose d x := dist u (g x).
pose P := @aer_flux_moment_term R X A d p a D c.
exists P,(c* pow 2 p*(pow a p* v+pow D p* w)); split.
- exact (@aer_flux_moment_integral R X mu mm A d p a D c v w ma value ip).
- exact (aer_flux_moment_price size range zn vp cn price an entry vn volume
    dn rn cap moment yn vol).
- exact (@aer_flux_moment_sign R X A d p a D c cn).
move=> x ax mn G gc.
rewrite /P (@aer_flux_moment_inside R X A d p a D c x ax).
exact (@aer_flux_multiplier_power R j q qp p D a G c u M (g x)
  (andP range).1 dn an gc mn lip entries).
Qed.
End FluxMoment.
