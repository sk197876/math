(** OpenAI (2026), Lemma 2.5. Selection, identification
    and the inner mass estimate for a single integer. *)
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
  CountBall CountIdentification CountThreshold CountUniform
  TotalVariation VariationOpen MassVariation CountVariation.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section CountConclusion.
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
Hypotheses (sf : sm f) (fn : forall x, 0 <= f x).
Local Notation U b := [set x : X | N x < b].
Local Notation weak := (@aer_weak_estimate R m).
Local Notation err q := (U 2 `&` [set x | f x <> q%:R]).
Local Notation W := (omega * (2:R)^+m).
Local Notation natural := (measure_almost_everywhere vol
  [set x | U 2 x -> exists j : nat, f x = j%:R]).
Local Notation valF p := (valL (fun x => p x * f x)).
Variables (nu mu : set X -> \bar R).
Hypotheses (mn : is_measure nu) (rn : is_radon_measure nu)
  (mm : is_measure mu) (rm : is_radon_measure mu).
Local Notation M := (aer_mass_action mn rn mm rm).
Variable a : V -> R.

(** Source for [aer_scalar_conclusion]: blueprint lt:scalar
    and eq:lt:scalar-mass. The constants b and E are the
    distribution and area errors. In a normalised test p the
    chart density has already been included. *)
Record aer_scalar_conclusion (d w A b E : R) (q : nat) : Prop := {
  aer_selected_relative : (mu (err q) <= (d*w)%:E)%E;
  aer_selected_error : (mu (err q) <= (A*(2*b))%:E)%E;
  aer_selected_unique : forall r : nat, (mu (err r) <= (d*w)%:E)%E -> q = r;
  aer_selected_majority : forall Q : nat,
    ((w/2)%:E < mu (U (2:R)%R `&` [set x | f x = Q%:R]))%E -> q = Q;
  aer_selected_test : forall (p : V -> R) (s H z F : R) (Q : nat),
    s < 2 -> cont p -> cz_supported s p ->
    (forall x, `|p x| <= H) -> (forall x y, `|p x-p y| <= H*N (x-y)) ->
    int p 1 -> `|z - valF p| <= F -> F + b*H <= 1/4 -> `|z-Q%:R| <= 1/4 ->
    q = Q;
  aer_selected_mass : forall rho, aer_total_variation (M q%:R) rho ->
    (rho (U (1:R)%R) + mu (U (1:R)%R `&` [set x | f x <> q%:R]) <=
      (E + A * ((8+4*q%:R)*b))%:E)%E
}.

(** Source for [aer_count_conclusion]: blueprint lt:scalar.
    Use the same centre for all tests. The exceptional set is
    first measured in Lebesgue measure, then in reference volume. *)
Theorem aer_count_conclusion (d w A b E c : R) :
  (0 < m)%N -> natural -> mu (U 2) = w%:E -> 0 < w -> d < 1/2 ->
  0 <= A -> (forall x, U 1 x -> `|a x| <= A) ->
  (forall (Z : set X) (p : R), Z `<=` U 2 ->
    (vol Z <= p%:E)%E -> (mu Z <= (A * p)%:E)%E) ->
  aer_count_comparison f mn rn mm rm a E ->
  0 <= b -> 16*b < W -> A*(2*b) <= d*w ->
  weak (fun x => f x-c) b -> aer_count_test_bound f c b ->
  exists q : nat, aer_scalar_conclusion d w A b E q.
Proof.
move=> mp ints volume wp dh an ab wb area bn small rel est tests.
have [q [qc dist ex badq]] := aer_intermediate_count ints est bn small wb.
have exc : (mu (err q) <= (d*w)%:E)%E by apply: (le_trans badq); rewrite lee_fin.
exists q; constructor=> //.
- move=> r er; exact (aer_count_unique mm volume wp dh exc er).
- move=> Q maj; exact (aer_intermediate_majority mm wp dh exc maj).
- move=> p s H z F Q s2 cp op pb lip unit cmp bd hit.
  exact (aer_count_mass_test sf fn mp tests qc s2 cp op pb lip unit cmp bd hit).
move=> rho tv.
exact (aer_count_variation_sum sf fn mp tests dist ex an ab area tv badq).
Qed.
End CountConclusion.
