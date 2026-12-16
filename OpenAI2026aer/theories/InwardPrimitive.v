(** OpenAI (2026), Lemma 8.1. The primitive with the outer cutoff. *)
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
  InwardCutError InwardThinSource InwardRaySource MeanCutoff.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory numFieldTopology.Exports numFieldNormedType.Exports.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section InwardPrimitive.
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
Variables (p : nat) (r h : R).
Hypotheses (p3 : (3 <= p)%N) (rp : 0 < r) (hp : 0 < h) (small : 8*h <= 1).
Local Notation s := (fun x : V => N x^+2).
Local Notation depth := (aer_inward_depth r).
Local Notation thin := (aer_inward_thin p r h f).
Local Notation phi := (aer_phi p r).
Local Notation ball := [set x : V | s x < r^+2].
Local Notation cap k C := (10*(2^+k * C)).
Local Notation mask := (aer_inward_cut r h f).
Local Notation rate := (aer_inward_cut_rate df r h).
Local Notation bulk := (aer_inward_bulk p r h f).

(** Source for [aer_inward_primitive]: blueprint eq:in:radialfield.
    Multiply the radial primitive by the outer cutoff. The
    coefficient of the field x in chart coordinates is this
    function divided by the volume density of the chart. *)
Theorem aer_inward_primitive (k : nat) (C : R) (g : V -> R) (G : V -> H) :
  0 < C -> is_norm_class_one_field N abs ball g G ->
  (forall x, ball x -> `|g x| <= C /\ forall v, `|G x v| <= C/r*N v) ->
  exists F : V -> R, exists P : V -> H, is_norm_class_one_field N abs setT F P /\
    forall x,
    [ /\ (4*h < depth (s x) -> F x = 0 /\ forall v, P x v = 0),
      `|F x| <= cap k C*h^+2* phi (s x),
      (forall v, B x v = 0 -> `|P x v| <= cap k.+1 C*h^+2* phi (s x)/r*N v),
      `|k.+1%:R * F x + P x x - g x*thin (s x)| <=
        2*M*cap k C*4^+p*h^+p.+1*bulk (s x) &
      (k.+1%:R * F x + P x x <> g x*thin (s x) -> h*r < r-N x < 2*h*r) ].
Proof.
move=> cp sg bound.
have [J [L [dl data]]] := @aer_inward_ray_source R m f df M profile p r h p3 rp hp small
  k C g G cp sg bound.
have [A [da evalA]] := @aer_inward_mask_field R m f df M profile r h.
have [D0 [d0 eval0]] := aer_scalar_field_product da dl.
have [P [dp evalP]] := aer_scalar_field_factor (-1) d0.
pose F (x : V) := -(mask (s x)*J x).
have eqn : (fun x => -1 * (mask (s x)*J x)) = F by apply: funext=> x; rewrite mulN1r.
rewrite eqn in dp.
have law x v : P x v =
    -((2*B x v*rate (s x))*J x + mask (s x)*L x v).
  by rewrite (evalP _ _ I) mulN1r (eval0 _ _ I) evalA.
exists F,P; split=> // x.
have sn := sqr_ge0 (N x).
have pp := leq_trans (erefl true : (1 <= 3)%N) p3.
have wn := (andP (aer_phi_bounds p r sn)).1.
have cut := aer_inward_profile_cut profile.
have [mn hi] := andP (aer_mean_range cut (depth (s x)/h)).
have two : 0 <= (2:R) by lra.
have cn d := mulr_ge0 (ler0n R 10) (mulr_ge0 (exprn_ge0 d two) (ltW cp)).
have off (lo : 4*h < depth (s x)) : F x = 0 /\ forall v, P x v = 0.
  have [nil nil'] := @aer_inward_cut_off R f df M profile r h hp (s x) lo.
  split; first by rewrite /F nil mul0r oppr0.
  by move=> v; rewrite law nil nil' mulr0 !mul0r addr0 oppr0.
have keep : g x*thin (s x) = mask (s x)*(g x*thin (s x)).
  by rewrite (mulrCA (mask (s x)) (g x)) (@aer_inward_cut_preserves R f df M profile p r h rp hp small _ pp sn).
have div : k.+1%:R * F x + P x x - g x*thin (s x) = -(2*s x*rate (s x)*J x).
  rewrite keep /F law -(inner_norm_sqr hB).
  case: (leP (depth (s x)) (4*h))=> test.
  - have [rad _ _ _] := data x (aer_inward_inner_radius rp small test).
    rewrite -[g x*thin _]opprK -rad; ring.
  have [nil nil'] := @aer_inward_cut_off R f df M profile r h hp (s x) test.
  by rewrite nil nil'; ring.
split=> //.
- case: (leP (depth (s x)) (4*h))=> test.
  + have [_ val _ _] := data x (aer_inward_inner_radius rp small test).
    rewrite /F normrN normrM (ger0_norm mn).
    exact (le_trans (ler_piMl (normr_ge0 _) hi) val).
  rewrite (off test).1 normr0.
  exact (mulr_ge0 (mulr_ge0 (cn _) (sqr_ge0 _)) wn).
- move=> v orth.
  case: (leP (depth (s x)) (4*h))=> test.
  + have [_ _ _ grad] := data x (aer_inward_inner_radius rp small test).
    rewrite law orth !mulr0 !mul0r add0r normrN normrM (ger0_norm mn).
    exact (le_trans (ler_piMl (normr_ge0 _) hi) (grad _ orth)).
  rewrite (off test).2 normr0.
  exact (mulr_ge0 (divr_ge0 (mulr_ge0 (mulr_ge0 (cn _) (sqr_ge0 _)) wn) (ltW rp))
    (inner_norm_nonnegative hB v)).
- rewrite div normrN.
  apply: (@aer_inward_cut_error R f df M profile p r h rp hp small (s x) (J x) _
    sn (cn k))=> high.
  by have [_ _ edge _] := data x high.
move=> ne.
apply: (@aer_inward_cut_interval R f df M profile r h rp hp small (N x)
  (inner_norm_nonnegative hB x))=> nil.
apply: ne; apply/eqP; rewrite -subr_eq0 div nil mulr0 mul0r oppr0 eqxx.
done.
Qed.
End InwardPrimitive.
