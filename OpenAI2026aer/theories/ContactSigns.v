(** OpenAI (2026), Lemma 4.1. The increments do not depend
    on the upper endpoint of the potential. Their signs imply
    both inequalities of the contact lemma. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals constructive_ereal topology
  set_interval normedtype ring lra.
From Federer Require Import RealMetricBackground MetricProductBackground
  MetricSubsetBackground CompactMetricSubset TopologicalProductMaps
  CompactMaximum InnerNorm InnerMetric GrassmannAbbreviations EuclideanInnerProduct
  EuclideanCoordinateMetric FiniteCoordinates RealCurveDerivativeUP
  EuclideanCoordinateLineTopology InnerNormedTopology
  RealCurveDerivativeLaws RealCurveDerivativeAlgebra
  RealCurvePolynomialDerivatives RealSegmentIntegralDifference
  SummableRealFunctionUP MeasureSubsetIntegral LebesgueScalarMeasure.
From OpenAI2026aer Require Import ContactAction ContactActionAlgebra
  ContactInterval ContactPrimitive ContactDerivative ContactPotential
  ContactHeat ContactConvolution ContactCurves.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.
Import numFieldTopology.Exports numFieldNormedType.Exports.

Section Signs.
Variable R : realType.
Variable n : nat.
Local Notation line := (real_line_metric R).
Local Notation hB := (@euclidean_inner_productP R n).
Local Notation X := (inner_metric_space hB).
Local Notation Y := (metric_product [the metricType R of X]
  [the metricType R of line]).
Local Notation e := (@coordinate_basis R n).
Local Notation der := (@has_real_curve_derivative R).
Local Notation P := (@aer_contact_potential R X).
Local Notation I := (@aer_contact_integral R).
Variable k : X * line -> line.

(** Source for [aer_contact_increment]: blueprint ct:contact.
    A positive increment is a decrease of the potential
    when the scale increases. *)
Definition aer_contact_increment (r : R) (y : X * line) : line :=
  P k 0 y - P k 0 (y.1,y.2+r).
Local Notation F := aer_contact_increment.

(** Source for [aer_contact_increment_independent]: blueprint ct:contact.
    The two terms at the top cancel. *)
Lemma aer_contact_increment_independent (T r : R) (x : X) (s : R) :
    F r (x,s) = P k T (x,s) - P k T (x,s+r).
Proof. rewrite /F /P /=; ring. Qed.

Hypothesis ck : continuous k.

(** Source for [aer_contact_increment_continuous]: blueprint ct:contact.
    Each increment is a continuous test for the limiting
    probability. *)
Lemma aer_contact_increment_continuous (r : R) : continuous (F r).
Proof.
have cp := @aer_contact_potential_continuous R X k ck 0 (lexx _).
have cs : continuous (fun y : X * line => (y.2 + r : line)).
  move=> y; exact (@continuousD R R^o (X * line)%type snd (fun _ => r) y
    (@second_projection_continuous X line y)
    (@cst_continuous (X * line)%type line r y)).
have cq := @aer_contact_pair X line line (X * line)%type (P k 0)
  fst _ cp (@first_projection_continuous X line) cs.
move=> y; exact (@continuousB R R^o (X * line)%type (P k 0)
  (fun y => P k 0 (y.1,y.2+r)) y (cp y) (cq y)).
Qed.

Variable Z : topologicalType.
Variable j : Z -> X.
Variable A : (Z -> R) -> R.
Variable b : R.
Local Notation H := (@aer_contact_convolution R n Z j A).
Hypothesis cj : continuous j.
Hypothesis cz : compact (@setT Z).
Hypothesis act : @aer_contact_action R Z setT A b.

(** Source for [aer_contact_increment_value]: blueprint ct:contact.
    Convolution commutes with the difference of the two values. *)
Theorem aer_contact_increment_value (T r : R) (x : X) (s : R) :
    0 <= T -> H (F r) (x,s) = H (P k T) (x,s) - H (P k T) (x,s+r).
Proof.
move=> tp.
have cp := @aer_contact_potential_continuous R X k ck T tp.
have cf t := @aer_contact_translate R n Z j cj (P k T) x t cp.
rewrite /H /= -(@aer_contact_action_sub R Z _ _ _ act _ _ (cf s) (cf (s+r))).
congr A; apply: funext=> z.
exact: aer_contact_increment_independent.
Qed.

(** Source for [aer_contact_increment_integral]: blueprint ct:contact.
    Its value is the scale integral of the convolution with
    the heat kernel weighted by the scale. *)
Theorem aer_contact_increment_integral (x : X) (s v : R) :
    0 < s -> s <= v -> I s v (fun t => t * H k (x,t)) = H (F (v-s)) (x,s).
Proof.
move=> sp sv.
have ch := @aer_contact_convolution_continuous R n Z j A b cj cz act k ck.
have cf := @aer_contact_density_section R X (H k) ch x.
pose g t := 0 - H (P k 0) (x,t).
have diff t : s <= t <= v -> der g t (t * H k (x,t)).
  move=> /andP[st _].
  have df := @aer_contact_convolution_time R n Z j A b cj cz act
    k 0 x t ck (lexx _) (lt_le_trans sp st).
  have h := has_real_curve_derivative_subtract
    (@aer_contact_constant_derivative R 0 t) df.
  by rewrite sub0r opprK in h.
rewrite (@aer_contact_primitive_value R _ g s v sp sv cf diff)
  (@aer_contact_increment_value 0 _ _ _ (lexx _)).
by rewrite [s + _]addrC subrK /g; ring.
Qed.

(** Source for [aer_contact_signs]: blueprint ct:contact.
    The right derivative at the contact point has nonpositive
    sign. The increment itself gives the full interval inequality
    with respect to Lebesgue measure. *)
Theorem aer_contact_signs (x : X) (s : R) :
    0 < s -> (forall r, 0 <= r -> 0 <= H (F r) (x,s)) ->
    0 <= H k (x,s) /\ forall v, s <= v -> exists w, 0 <= w /\
      is_measure_subset_integral (@lebesgue_scalar_measure R) `[s,v]
        (real_total_integrand (fun t => t * H k (x,t))) w%:E.
Proof.
move=> sp good.
split.
- have df := @aer_contact_convolution_time R n Z j A b cj cz act
    k 0 x s ck (lexx _) sp.
  have hi : -(s * H k (x,s)) <= 0.
    apply: (@aer_contact_right R _ s _ 1 ltr01 df)=> h /andP[hp _].
    have h' := good h (ltW hp).
    by rewrite (@aer_contact_increment_value 0 _ _ _ (lexx _)) subr_ge0 in h'.
  by rewrite oppr_le0 pmulr_rge0 // in hi.
- move=> v sv; exists (H (F (v-s)) (x,s)); split.
  + by apply: good; rewrite subr_ge0.
  + rewrite -(@aer_contact_increment_integral x s v sp sv).
    have ch := @aer_contact_convolution_continuous R n Z j A b cj cz act k ck.
    exact (@aer_contact_integral_value R s v _ sv
      (@aer_contact_density_section R X (H k) ch x)).
Qed.
End Signs.
