(** OpenAI (2026), Lemma 2.5. Consequences of the area
    comparison in coordinates on the outer ball. *)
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
  PotentialProfile GradientRow GradientData CountGradient CountVariation.
From Federer Require Import RealMetricBackground BorelFunctionUP BorelFunctionBasic
  BorelFiniteRealProduct TopologicalBorel NormClassZeroTopology ScalarSignBorel
  EuclideanDistributionMeasureContext MeasureIntegralUniqueness.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section ScalarArea.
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

(** Source for [aer_scalar_area]: blueprint eq:lt:count-area.
    Tests may reach the boundary of the ball. The discrepancy
    is measured on the open ball. *)
Definition aer_scalar_area (E : R) :=
  forall (g : V -> R) (H : R), bor g -> 0 <= H -> (forall x, `|g x| <= H) -> off g ->
    exists z w : R, [ /\ intm nu g z, int (fun x => g x * a x * f x) w & `|z-w| <= E*H ].

Variables (r : V -> R) (E B : R).
Hypotheses (area : aer_scalar_area E) (br : bor r) (bn : 0 <= B)
  (rb : forall x, `|r x| <= B) (ro : off r)
  (inv : forall x, outer x -> r x = (a x)^-1)
  (ap : forall x, outer x -> 0 < a x).

(** Source for [aer_scalar_summable]: blueprint lt:scalar.
    Test with the reciprocal density on the outer ball.
    The count has been extended by zero. *)
Lemma aer_scalar_summable : off f -> sm f.
Proof.
move=> fo.
have [z [w [_ wi _]]] := @area r B br bn rb ro.
have eq : (fun x => r x * a x * f x) = f.
  apply: funext=> x; case: (pselect (outer x))=> ux.
  - by rewrite (@inv x ux) mulVf ?mul1r //; exact (lt0r_neq0 (@ap x ux)).
  by rewrite (@fo x ux) mulr0.
by exists w; rewrite -eq.
Qed.

(** Source for [aer_scalar_division]: blueprint eq:lt:count-area.
    Only the upper bound for the reciprocal density enters
    the estimate on a divided test. *)
Lemma aer_scalar_division : aer_count_division f nu a (E*B).
Proof.
move=> p s H z w s4 cp op pb zi wi.
have po : off p.
  move=> x out; apply: op.
  by apply: (lt_le_trans s4); rewrite leNgt; apply/negP.
have pc : continuous (p : X -> line).
  move=> x.
  have cf := @norm_class_zero_continuous_at R V R^o N abs (inner_norm_real_norm hB)
    (@scalar_absolute_value_norm R) _ _ x cp I.
  exact (continuous_comp (continuous_comp (@euclidean_distribution_inner_to_norm R m x) cf)
    (@scalar_norm_real_identity_continuous R (p x))).
pose g x := p x * r x.
have bg : bor g := borel_finite_real_product (continuous_borel_function pc) br.
have hb x : `|g x| <= B*H.
  rewrite /g normrM mulrC; exact (ler_pM (normr_ge0 _) (normr_ge0 _) (rb x) (pb x)).
have go : off g by move=> x out; rewrite /g (po x out) mul0r.
have hn := le_trans (normr_ge0 _) (pb 0).
have [z' [w' [zi' wi' cmp]]] := @area g (B*H) bg (mulr_ge0 bn hn) hb go.
have eq : g = (fun x => p x / a x).
  apply: funext=> x; rewrite /g; case: (pselect (outer x))=> ux.
  - by rewrite (@inv x ux).
  by rewrite (po _ ux) !mul0r.
have same : (fun x => g x * a x * f x) = (fun x => p x * f x).
  apply: funext=> x; rewrite eq; case: (pselect (outer x))=> ux.
  - by rewrite divfK //; exact (lt0r_neq0 (@ap x ux)).
  by rewrite (po _ ux) !mul0r.
rewrite eq in zi'; rewrite same in wi'.
have -> : z = z' by have he := measure_integral_unique zi zi'; injection he.
have -> : w = w' by have he := measure_integral_unique wi wi'; injection he.
by rewrite -mulrA.
Qed.
End ScalarArea.
