(** OpenAI (2026), Lemma 2.5. State the conclusion with
    the extended density count and the two Radon measures. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets cardinality functions reals constructive_ereal ereal topology ring lra.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct
  InnerNorm InnerNormInequalities InnerMetric MetricClosedBalls RealNormUP NormMetric
  NormDifferentialUP NormClassOneUP NormRegularity HilbertFormCompactness
  FiniteNormEquivalence EuclideanLebesgueDimensions EuclideanBallVolume
  MeasureUP MeasureBasic MeasureIntegralUP MeasureAlmostUP SummableRealFunctionUP
  CompactSupportFunctionUP RadonMeasureUP RadonCompactScalarIntegral.
From CalderonZygmund1952 Require Import CompactPartial.
From OpenAI2026aer Require Import PotentialMeasure PotentialSigned PotentialDensity
  PotentialGradient PotentialWeakSum CountMeasure CountAction CountPotential
  PotentialProfile GradientRow GradientData CountGradient CountVariation CountConclusion ScalarArea.
From Federer Require Import RealMetricBackground BorelFunctionUP BorelFunctionBasic
  BorelFiniteRealProduct TopologicalBorel NormClassZeroTopology ScalarSignBorel
  EuclideanDistributionMeasureContext MeasureIntegralUniqueness.

From OpenAI2026aer Require Import CountConclusion TotalVariation MassVariation
  CountPropagation ScalarTests.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section ScalarSelection.
Variables (R : realType) (m : nat).
Local Notation hB := (@euclidean_inner_productP R m).
Local Notation N := (inner_norm hB).
Local Notation X := (inner_metric_space hB).
Local Notation V := (R_n R m).
Local Notation vol := (@euclidean_lebesgue_measure R m).
Local Notation omega := (euclidean_unit_ball_volume R m).
Local Notation int f b := (is_measure_integral vol (real_total_integrand f) b%:E).
Local Notation abs := (fun x : R^o => `|x|).
Local Notation cont f := (@norm_class_zero R V R^o N abs (fun _ => True) f).

Local Notation valL := (@aer_integral_value R m vol).
Local Notation signed := (aer_signed_measure R m).
Local Notation sm f := (summable_real_functions vol f).
Variable f : V -> R.

Variable nu : set X -> \bar R.
Variable a : V -> R.
Local Notation quotient p z :=
  (is_measure_integral nu (real_total_integrand (fun x => p x / a x)) z%:E).

Local Notation line := (real_line_metric R).
Local Notation bor g := (is_borel_function (g : X -> line)).
Local Notation U b := [set x : X | N x < b].
Local Notation intm mu g z := (is_measure_integral mu (real_total_integrand g) z%:E).
Local Notation outer := (U (4:R)%R).
Local Notation off g := (forall x, ~ outer x -> g x = 0).
Variable mu : set X -> \bar R.
Hypotheses (mn : is_measure nu) (rn : is_radon_measure nu)
  (mm : is_measure mu) (rm : is_radon_measure mu).
Local Notation K := (@compactly_supported_continuous_functions R X).
Local Notation proj := (radon_compact_integral mn rn).
Local Notation ref := (radon_compact_integral mm rm).
Variable count : V -> \bar R.
Variables (A d eps B J w : R) (q : nat).
Local Notation err r j := (U r `&` [set x | count x <> (j%:R)%:E]).
Local Notation level j := (U 2 `&` [set x | count x = (j%:R)%:E]).
Local Notation action := (aer_mass_action mn rn mm rm q%:R).

(** Source for [aer_ball_selection]: blueprint lt:scalar and
    eq:lt:scalar-mass. The same integer works in the relative
    volume estimate, both identification criteria and the
    estimate of the mass error. *)
Record aer_ball_selection : Prop := {
  aer_ball_volume : mu (U 2) = w%:E;
  aer_ball_exception : (mu (err (2:R)%R q) <= (d*w)%:E)%E;
  aer_ball_error : (mu (err (2:R)%R q) <= (A*(2*(B*eps)))%:E)%E;
  aer_ball_unique : forall r : nat, (mu (err (2:R)%R r) <= (d*w)%:E)%E -> q = r;
  aer_ball_majority : forall Q : nat, ((w/2)%:E < mu (level Q))%E -> q = Q;
  aer_ball_test : forall (g : V -> R) (H L s : R) (Q : nat),
    K g -> s < 2 -> cz_supported s g -> 0 <= H -> (forall x, `|g x| <= H) ->
    ref g = 1 -> cont (fun x => g x * a x) -> (forall x, `|g x * a x| <= L) ->
    (forall x y, `|g x * a x - g y * a y| <= L*N (x-y)) ->
    J*eps*H+B*eps*L <= 1/4 -> `|proj g-Q%:R| <= 1/4 -> q = Q;
  aer_ball_variation : exists rho, aer_total_variation action rho;
  aer_ball_mass : forall rho, aer_total_variation action rho ->
    (rho (U (1:R)%R) + mu (err (1:R)%R q) <= ((J + A*((8+4*q%:R)*B))*eps)%:E)%E
}.

(** Source for [aer_ball_selection_intro]: blueprint lt:scalar.
    Pass to the original count. For the smooth average criterion
    it is enough to bound the Lipschitz constant of the product
    of the test with the volume factor. *)
Lemma aer_ball_selection_intro :
  aer_scalar_area f nu a (J*eps) -> aer_scalar_reference a mu ->
  (forall (G : set X) (r : nat), G `<=` outer ->
    mu (G `&` [set x | count x <> (r%:R)%:E]) = mu (G `&` [set x | f x <> r%:R])) ->
  (forall r : nat, mu (level r) = mu (U 2 `&` [set x | f x = r%:R])) ->
  mu (U 2) = w%:E -> aer_scalar_conclusion f mn rn mm rm d w A (B*eps) (J*eps) q ->
  aer_ball_selection.
Proof.
move=> area reference err_eq level_eq vol2 sel.
have sub : U 2 `<=` outer by move=> x nx; apply: (lt_trans nx); rewrite ltr_nat.
constructor=> //.
- by rewrite (err_eq _ _ sub); exact (aer_selected_relative sel).
- by rewrite (err_eq _ _ sub); exact (aer_selected_error sel).
- by move=> r; rewrite (err_eq _ _ sub); apply: (aer_selected_unique sel).
- by move=> Q; rewrite (level_eq Q); apply: (aer_selected_majority sel).
- move=> g H L s Q kg hs og hn bd unit cg bound lip small hit.
  have go : off g.
    move=> x no; apply: og; apply: (lt_le_trans hs).
    case: (leP 2 (N x))=> // nx; exfalso; exact (no (sub x nx)).
  have op : cz_supported s (fun x => g x * a x).
    by move=> x nx; rewrite (og x nx) mul0r.
  exact (aer_scalar_normalised area reference sel kg go hn bd unit hs cg op bound lip small hit).
- exact (aer_mass_variation mn rn mm rm (ler0n R q)).
move=> rho tv.
have sub1 : U 1 `<=` outer by move=> x nx; apply: (lt_trans nx); rewrite ltr1n.
rewrite (err_eq _ _ sub1).
have eq : (J + A*((8+4*q%:R)*B))*eps = J*eps + A*((8+4*q%:R)*(B*eps)) by ring.
by rewrite eq; exact (aer_selected_mass sel tv).
Qed.
End ScalarSelection.
