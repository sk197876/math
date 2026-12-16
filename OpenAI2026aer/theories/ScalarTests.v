(** OpenAI (2026), Lemma 2.5. The comparison on the
    inner ball and the test for the prescribed multiplicity. *)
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

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section ScalarTests.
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

(** Source for [aer_scalar_reference]: blueprint eq:st:scaled-volume.
    This is the change of variables for reference volume
    restricted to functions vanishing outside the outer ball. *)
Definition aer_scalar_reference :=
  forall (g : V -> R) (z : R), off g -> intm mu g z -> int (fun x => g x * a x) z.

Variable E : R.
Hypotheses (area : aer_scalar_area f nu a E) (reference : aer_scalar_reference).

(** Source for [aer_scalar_pairings]: blueprint eq:lt:count-area.
    Use the compact test integrals of the two Radon measures. *)
Lemma aer_scalar_pairings (g : V -> R) (H : R) :
  K g -> off g -> 0 <= H -> (forall x, `|g x| <= H) ->
  int (fun x => g x * a x) (ref g) /\
  exists w : R, int (fun x => g x * a x * f x) w /\ `|proj g - w| <= E*H.
Proof.
move=> kg go hn hb; split.
- exact (@reference g (ref g) go (radon_compact_integral_laws mm rm kg)).
have [z [w [zi wi cmp]]] := @area g H (continuous_borel_function kg.1) hn hb go.
have same : proj g = z.
  by have he := measure_integral_unique (radon_compact_integral_laws mn rn kg) zi; injection he.
by exists w; rewrite same.
Qed.

(** Source for [aer_scalar_comparison]: blueprint eq:lt:scalar-mass.
    Apply the area comparison to the whole class of tests
    occurring in the supremum for the variation. *)
Lemma aer_scalar_comparison : aer_count_comparison f mn rn mm rm a E.
Proof.
move=> g kg sg gb.
have go : off g.
  move=> x out; apply: real_function_zero_off_support=> gx; apply: out.
  by apply: (lt_trans (sg _ gx)); rewrite ltr1n.
by have h := aer_scalar_pairings kg go ler01 gb; rewrite mulr1 in h.
Qed.

(** Source for [aer_scalar_normalised]: blueprint lt:scalar.
    A test on projected mass gives the same integer provided
    its product with the volume density has the stated bounds. *)
Theorem aer_scalar_normalised (g : V -> R) (H L s A b d w : R) (q Q : nat) :
  aer_scalar_conclusion f mn rn mm rm d w A b E q ->
  K g -> off g -> 0 <= H -> (forall x, `|g x| <= H) -> ref g = 1 ->
  s < 2 -> cont (fun x => g x * a x) -> cz_supported s (fun x => g x * a x) ->
  (forall x, `|g x * a x| <= L) ->
  (forall x y, `|g x * a x - g y * a y| <= L*N (x-y)) ->
  E*H + b*L <= 1/4 -> `|proj g-Q%:R| <= 1/4 -> q = Q.
Proof.
move=> sel kg go hn hb unit s2 cp op pb lip small hit.
have [vi [r [ri cmp]]] := aer_scalar_pairings kg go hn hb.
rewrite unit in vi.
apply: (aer_selected_test sel s2 cp op pb lip vi _ small hit).
by rewrite (aer_integral_value_eq ri).
Qed.
End ScalarTests.
