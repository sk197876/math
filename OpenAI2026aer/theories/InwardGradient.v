(** OpenAI (2026), Lemma 8.1. The gradient of the radial primitive. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets functions reals constructive_ereal ereal topology
  set_interval lra ring realfun normedtype.
From Federer Require Import TensorUP Hom Bilinear RealNormUP NormMetric NormDifferentialUP
  NormDifferentialDirectional NormClassOneUP NormRegularity NormRegularityOperations
  NormRegularityLocal ProductInnerDifferential NormBoundedLinearTopology
  InnerMetric InnerNorm InnerCauchy InnerNormInequalities GrassmannAbbreviations
  EuclideanInnerProduct HilbertFormCompactness InnerProductUP InnerProductLaws
  FiniteCoordinates EuclideanHomOperator HomOperatorNorm HomNormBound
  HomSpaceTopology NormClassZeroWhole EuclideanDistributionMeasureContext NormPowerScalar
  NormClassOneDirectionalField CoordinateClassSuccessor NormPartialDerivative
  RealMetricBackground RealCurveDerivativeUP RealCurveDerivativeLaws
  RealCurveDerivativeAlgebra RealCurvePolynomialDerivatives
  NormDifferentialLocal NormDifferentialLinear NormDifferentialArithmetic ScalarCoefficients
  NormHigherCurveDerivativeUP.
From Allard Require Import AllardRadialScalarRegularity AllardSliceProfile.
From OpenAI2026aer Require Import BundleCut RadiusSquare MeanHeightCalculus ScalarWeight
  InwardCollarDepth InwardCutoffProfile InwardZeroExtension RadialKernel RadialWeights
  InwardCutError InwardPrimitive InwardDecomposition MeanCutoff.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory numFieldTopology.Exports numFieldNormedType.Exports.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section InwardGradient.
Variables (R : realType) (m : nat).
Local Notation V := (R_n R m).
Local Notation hB := (@euclidean_inner_productP R m).
Local Notation B := (@euclidean_inner_product R m).
Local Notation N := (inner_norm hB).
Local Notation GN := (inner_norm_real_norm hB).
Local Notation X := (inner_metric_space hB).
Local Notation line := (real_line_metric R).
Local Notation abs := (fun x : R^o => `|x|).
Local Notation GA := (scalar_absolute_value_norm R).
Local Notation H := (Hom V R^o).
Local Notation D := (@has_real_curve_derivative R).
Local Notation e := (@coordinate_basis R m).
Variables (f df : R -> R) (M : R).
Hypothesis profile : aer_inward_profile f df M.
Variables (p : nat) (C : R).
Hypotheses (mp : (0 < m)%N) (p3 : (3 <= p)%N) (cp : 0 < C).
Local Notation s := (fun x : V => N x^+2).
Local Notation phase r := (aer_phi p r).
Local Notation phi r h := (aer_inward_thin p r h f).
Local Notation bulk r h := (aer_inward_bulk p r h f).
Local Notation ball r := [set x : V | N x^+2 < r^+2].
Local Notation frac := (@aer_inward_fraction R m).

(** Source for [aer_inward_solution]: blueprint eq:in:radialfield.
    These are the estimates on the scalar coefficient before
    dividing by the volume density in normal coordinates. *)
Record aer_inward_solution (r h L : R) (g F : V -> R) (P : V -> H) : Prop := {
  (** Source for [aer_inward_solution_field]: blueprint eq:in:radialfield. *)
  aer_inward_solution_field : is_norm_class_one_field N abs setT F P;
  (** Source for [aer_inward_solution_value]: blueprint eq:in:radialfield. *)
  aer_inward_solution_value : forall x, `|F x| <= L*h^+2* phase r (s x);
  (** Source for [aer_inward_solution_gradient]: blueprint eq:in:radialfield. *)
  aer_inward_solution_gradient : forall x v,
    `|P x v-frac x v*(g x* phi r h (s x))| <= L*h^+2* phase r (s x)/r*N v;
  (** Source for [aer_inward_solution_error]: blueprint eq:in:thinmass. *)
  aer_inward_solution_error : forall x,
    `|m%:R * F x + P x x - g x* phi r h (s x)| <= L*h^+p.+1*bulk r h (s x);
  (** Source for [aer_inward_solution_edge]: blueprint eq:in:thinmass. *)
  aer_inward_solution_edge : forall x, m%:R * F x + P x x <> g x* phi r h (s x) ->
    h*r < r-N x < 2*h*r;
  (** Source for [aer_inward_solution_off]: blueprint eq:in:radialfield. *)
  aer_inward_solution_off : forall x, r^+2 <= s x -> F x = 0 /\ forall v, P x v = 0
}.

(** Source for [aer_inward_gradient]: blueprint eq:in:radialfield.
    A single constant suffices for all admissible scales and
    multipliers. The inner cutoff removes the origin and the
    estimates imply vanishing up to first order at the outer edge. *)
Theorem aer_inward_gradient :
  exists L : R, 0 < L /\ forall (r h : R) (g : V -> R) (G : V -> H),
    0 < r -> 0 < h -> 8*h <= 1 ->
    is_norm_class_one_field N abs (ball r) g G ->
    (forall x, ball r x -> `|g x| <= C /\ forall v, `|G x v| <= C/r*N v) ->
    exists F P, aer_inward_solution r h L g F P.
Proof.
pose k := m.-1.
have dim : (k.+1%:R : R) = m%:R by rewrite /k prednK.
pose K := 10*(2^+k*C).
pose T := 10*(2^+k.+1*C).
pose J := 2*M*K*4^+p.
pose A := T+2*(J+k.+1%:R*K).
pose L := K+J+A.
have two : 0 < (2:R) by lra.
have kp : 0 < K by rewrite /K mulr_gt0 ?ltr0n // mulr_gt0 ?exprn_gt0.
have tn : 0 <= T by rewrite /T mulr_ge0 ?ler0n // mulr_ge0 ?exprn_ge0 ?ltW.
have mn := le_trans ler01 (aer_inward_profile_constant profile).
have jn := mulr_ge0 (mulr_ge0 (mulr_ge0 (ltW two) mn) (ltW kp)) (exprn_ge0 p (ler0n R 4)).
have an : 0 <= A.
  exact (addr_ge0 tn (mulr_ge0 (ltW two)
    (addr_ge0 jn (mulr_ge0 (ler0n R _) (ltW kp))))).
have jl : J <= L by rewrite /L /J; lra.
have kl : K <= L by rewrite /L /J; lra.
have al : A <= L by rewrite /L /J; lra.
have lp := lt_le_trans kp kl.
have pp := leq_trans (erefl true : (1 <= 3)%N) p3.
exists L; split=> // r h g G rp hp small dg bound.
have [F [P [dp data]]] := @aer_inward_primitive R m f df M profile p r h p3 rp hp small
  k C g G cp dg bound.
exists F,P.
have val x : `|F x| <= L*h^+2* phase r (s x).
  have [_ le _ _ _] := data x.
  exact (le_trans le (ler_wpM2r (andP (aer_phi_bounds p r (sqr_ge0 (N x)))).1
    (ler_wpM2r (sqr_ge0 h) kl))).
have grad x v : `|P x v-frac x v*(g x* phi r h (s x))| <= L*h^+2* phase r (s x)/r*N v.
  have sn := sqr_ge0 (N x).
  have wn := (andP (aer_phi_bounds p r sn)).1.
  have vn := inner_norm_nonnegative hB v.
  have [off le ang err _] := data x.
  case: (leP (aer_inward_depth r (s x)) (4*h))=> zone; last first.
    have [nil _] := @aer_inward_cut_off R f df M profile r h hp (s x) zone.
    have keep := @aer_inward_cut_preserves R f df M profile p r h rp hp small _ pp sn.
    rewrite nil mul0r in keep.
    rewrite (off zone).2 -keep !mulr0 subrr normr0.
    exact (mulr_ge0 (divr_ge0 (mulr_ge0 (mulr_ge0 (ltW lp) (sqr_ge0 _)) wn) (ltW rp)) vn).
  have high := aer_inward_inner_radius rp small zone.
  have small0 := le_trans err (@aer_inward_cut_small R f df M profile p r h hp small
    (s x) J pp sn jn).
  have angular u (orth : B x u = 0) : `|P x u| <= T*(h^+2* phase r (s x))/r*N u.
    by rewrite (mulrA T); exact (ang _ orth).
  have value : `|F x| <= K*(h^+2* phase r (s x)) by rewrite (mulrA K).
  have error : `|k.+1%:R*F x + P x x - g x* phi r h (s x)| <= J*(h^+2* phase r (s x)).
    by rewrite (mulrA J).
  have est := @aer_inward_scalar_gradient R m x v (P x) r k.+1%:R (F x)
    (g x* phi r h (s x)) _ K J T rp high (ler0n R _) value error angular tn
    (mulr_ge0 (sqr_ge0 h) wn).
  apply: (le_trans est).
  change (is_true (A*(h^+2* phase r (s x))/r*N v <= L*h^+2* phase r (s x)/r*N v)).
  rewrite (mulrA A).
  have inv : 0 <= r^-1 by rewrite invr_ge0 ltW.
  exact (ler_wpM2r vn (ler_wpM2r inv
    (ler_wpM2r wn (ler_wpM2r (sqr_ge0 h) al)))).
constructor=> //.
- move=> x.
  have [_ _ _ err _] := data x.
  have cut := aer_inward_profile_cut profile.
  have bn := (andP (@aer_inward_split_bounds R p r h f (aer_mean_range cut) _ (sqr_ge0 (N x))).2).1.
  rewrite -dim.
  exact (le_trans err (ler_wpM2r bn (ler_wpM2r (ltW (exprn_gt0 p.+1 hp)) jl))).
- move=> x; rewrite -dim.
  by have [_ _ _ _ edge] := data x.
move=> x high.
have zero := aer_phi_outside pp rp high.
have fx := val x.
rewrite zero mulr0 normr_le0 in fx.
split; first exact (eqP fx).
move=> v; have vx := grad x v.
rewrite /aer_inward_thin zero !mulr0 !mul0r subr0 normr_le0 in vx.
exact (eqP vx).
Qed.
End InwardGradient.
