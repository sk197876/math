(** OpenAI (2026), Lemma 5.1. The stopping domain for the charge. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets cardinality reals constructive_ereal ereal
  topology set_interval normedtype ring lra.
From Federer Require Import RealMetricBackground MetricProductBackground
  MetricSubsetBackground InnerNorm InnerMetric InnerNormedTopology
  GrassmannAbbreviations EuclideanInnerProduct EuclideanCoordinateTopology
  EuclideanLebesgueHaar FiniteCoordinates RealExponentialUP RealExponentialSealed
  RealExponentialLaws FlatExponentialPowerBound RealPower CircularTrigonometryUP
  CircularTrigonometrySealed RealTrigonometryUP MetricClosedBalls.
From Federer Require Import NonnegativeSum NonnegativeSumScale NonnegativeSumAdd
  NonnegativeSumSupport.
From OpenAI2026aer Require Import GaussianKernel ContactCell ContactGaussian
  ContactHeatKernel ContactScalar.
From Federer Require Import MeasureUP MeasureBasic MeasureIntegralUP
  MeasureSubsetIntegral MeasureAlmostUP MeasureAlmostBasic
  SummableRealFunctionUP SummableRealArithmetic StieltjesDistributionFunction
  MeasureRestriction TopologicalBorel RealTotalCharacteristicBounds.
From Allard Require Import AllardRadonMeasures AllardWeakTopology.
From OpenAI2026aer Require Import ContactTransfer ContactBorelSource ContactMeasure
  ContactRoom ContactGaussianComparison ContactThreshold.
From Federer Require Import CompactMetricSubset TopologicalProductMaps.
From OpenAI2026aer Require Import ContactAction ContactConvolution ContactHeat
  ContactBorel ContactOscillation.

From OpenAI2026aer Require Import ContactDomain ContactTests ExcessStrip ExcessStop.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.
Import numFieldTopology.Exports numFieldNormedType.Exports.

Section ExcessStripGaussian.
Variable R : realType.
Variable n : nat.
Local Notation line := (real_line_metric R).
Local Notation hB := (@euclidean_inner_productP R n).
Local Notation X := (inner_metric_space hB).
Local Notation V := [the metricType R of X].
Variable l : R.
Local Notation cube := (@aer_contact_cube R n l).
Local Notation v := (@aer_contact_lattice_vector R n l).
Local Notation K := (@aer_contact_gaussian R n l).
Local Notation measure := (set X -> \bar R).
Local Notation F := (@aer_contact_average R n K).
Local Notation C := (@aer_contact_oscillation_constant R n).
Variable tau : measure.
Hypothesis lp : 0 < l.
Hypothesis ft : @aer_contact_finite_measure R V tau.
Let mt := aer_contact_is_measure ft.
Variables a c d : R.
Local Notation Y := (metric_product V [the metricType R of line]).
Hypothesis ap : 0 < a.

(** Source for [aer_excess_convolution]: blueprint ex:new-bottom-setting.
    The kernel extended below a gives a jointly continuous
    representative on the whole product. *)
Lemma aer_excess_convolution :
    exists W : Y -> line, continuous W /\
      forall x s, a <= s -> W (x,s) = F tau (x,s).
Proof.
have [k [p [q [heat [per [_ eq]]]]]] := @aer_contact_periodised_heat R n a l ap lp.
have ck := @aer_contact_heat_continuous R n a k p q heat.
have ce := @aer_contact_cube_compact R n l.
have [r [br rep]] := @aer_contact_borel_cover R n l cube ce
  (@aer_contact_cover_cube R n l lp).
pose T := [the metricType R of (@metric_subset R V cube)].
pose j (z : T) := (val z : X).
pose A := @aer_contact_pull R V T r tau.
have cz := @compact_metric_subset_whole R V cube ce.
have cj := @metric_subset_inclusion_continuous R V cube.
have act := @aer_contact_pull_action R V T r cz br tau ft.
have ch := @aer_contact_convolution_continuous R n T j A _ cj cz act k ck.
exists (@aer_contact_convolution R n T j A k); split; first exact ch.
move=> x s le; symmetry; rewrite /F /aer_contact_convolution /A /aer_contact_pull /=.
  congr (@radon_value R V tau _); apply: funext=> y.
  have [z yz] := rep y.
  by rewrite /K (eq _ s le) /j yz opprB addrA addrAC per.
Qed.

Hypotheses (ac : a < c) (top : forall x, F tau (x,c) < d).

(** Source for [aer_excess_strip_gaussian]: blueprint
    ex:new-bottom-setting and eq:ex:threshold-control.
    Choose the threshold event together with the domain.
    The event is closed even before restriction to the
    compact set of representatives. *)
Theorem aer_excess_strip_gaussian :
    exists D H : set Y, [ /\ @aer_contact_domain R V a c D,
      @aer_contact_periodic_domain R n l D, closed H &
      forall x s, @aer_contact_boundary R V D (x,s) ->
        [ /\ a <= s <= c,
          forall v, s <= v <= c -> F tau (x,v) <= d &
          if pselect (H (x,s)) then
            exists t, s <= t < c /\ F tau (x,t) = d
          else s = a ] ].
Proof.
have [W [cw test]] := aer_excess_convolution.
have high x : W (x,c) < d by rewrite (test x _ (ltW ac)); exact (top x).
exists (@aer_excess_strip R V a c d W),(@aer_excess_hit R V a c d W).
split; first exact (@aer_excess_strip_domain R V a c d W cw ap ac).
- move=> x s z [lo good]; split=> // t range0.
  have st := (andP range0).1.
  have pos := le_lt_trans lo st.
  by rewrite /= (test _ _ (ltW pos))
    (@aer_contact_average_periodic R n l tau lp _ (lt_trans ap pos)) -(test _ _ (ltW pos));
    exact (good t range0).
- exact (@aer_excess_hit_closed R V a c d W cw).
move=> x s bd.
have [range0 low stop] := @aer_excess_threshold R V a c d W cw ap ac high x s bd.
have lo := (andP range0).1.
split=> //.
- move=> v vv; rewrite -(test _ _ (le_trans lo (andP vv).1)); exact (low v vv).
case: pselect stop=> h stop; last exact stop.
have [t [range1 eqn]] := stop.
exists t; split=> //; by rewrite -(test _ _ (le_trans lo (andP range1).1)).
Qed.
End ExcessStripGaussian.
