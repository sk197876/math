(** OpenAI (2026), Proposition 7.3. Differentiating a quadratic height bound on the support *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets functions reals constructive_ereal ereal topology normedtype ring lra.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct Hom
  InnerNorm InnerMetric MetricClosedBalls MetricSubsetBackground MetricDensities
  EuclideanBallVolume MeasureSupport MeasureAlmostUP MeasureAlmostBasic
  MeasureApproximateTangentUP PartialFunctionUP.
From Federer Require Import NormDifferentialUP NormDifferentialLinear NormVanishingTangent
  NormDifferentialSubtraction NormMetric InnerNormedTopology TangentConeUP TangentConeBasic
  HilbertFormCompactness MeasureApproximateTangentBasic MeasureUP MeasureRestriction
  MetricDensityZeroPowerMass.
From Allard Require Import AllardGrassmann AllardVarifolds AllardLocalVarifolds
  AllardLocalIntegralDensity AllardLocalFirstVariation AllardCompactnessStatement AllardRectifiableVarifolds.
From Allard Require Import AllardBesicovitchMeasures.
From Federer Require Import CoveringFamilyUP RealNormUP.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section GluedZero.
Variables (R : realType) (m l : nat).
Local Notation n := (m+l)%N.
Local Notation IP d := (@euclidean_inner_productP R d).
Local Notation X d := (inner_metric_space (IP d)).
Local Notation E d := (R_n R d).
Local Notation N d := (inner_norm (IP d)).
Local Notation GN d := (inner_norm_real_norm (IP d)).
Variables (a : X n) (S A : set (X n)) (F : E n -> E l).
Local Notation tan := (norm_tangent_cone (N n) S a).
Local Notation ball r := (@metric_open_ball R (X n) a r).
Local Notation diff := (@has_norm_differential R (E n) (E l) (N n) (N l) A).


(** Source for [aer_glued_zero]: blueprint ce:center,
    eq:ce:geometry. The extension by zero of the discrepancy
    on the support has zero differential at the centre.
    Subtract this extension before applying the tangent
    version of Federer (1969), 3.1.22. *)
Theorem aer_glued_zero (L : Hom (E n) (E l)) C :
  0 < C -> tan 0 -> diff F a L ->
  (exists e, 0 < e /\ forall x, ball e x -> S x ->
    N l (F x) <= C*(N n (x-a))^+2) ->
  F a = 0 /\ forall v, tan v -> L v = 0.
Proof.
move=> cp at0 df [e [ep high]].
pose G (x : X n) := if pselect (S x) is left _ then F x else 0.
have bound x (bx : ball e x) : N l (G x) <= C*(N n (x-a))^+2.
  rewrite /G; case: pselect=> sx; first exact (high x bx sx).
  by rewrite (real_seminorm_zero (GN l).1) mulr_ge0 ?sqr_ge0 ?ltW.
have centre : ball e a by rewrite /metric_open_ball /= mdistxx.
have nil : G a = 0.
  have le := bound _ centre.
  rewrite subrr (real_seminorm_zero (GN n).1) expr2 mul0r mulr0 in le.
  by apply/eqP; rewrite -(inner_norm_eq0 (IP l)) eq_le le (inner_norm_nonnegative (IP l) _).
have dg : diff G a 0.
  constructor; first exact (norm_differential_interior df).
  - exact (@norm_bounded_linear_zero R (E n) (E l) (N n) (N l) (GN l)).
  move=> b bp.
  exists (Num.min e (b/C)); split; first by rewrite lt_min ep divr_gt0.
  move=> v _; rewrite lt_min=> /andP[ve vb].
  have near : ball e (a+v).
    by rewrite /metric_open_ball /= metric_sym inner_metric_distanceE addrAC subrr add0r.
  rewrite nil hom_zeroE !subr0.
  apply: le_trans (bound _ near) _.
  rewrite addrAC subrr add0r expr2 mulrA.
  apply: ler_wpM2r; first exact (inner_norm_nonnegative (IP n) _).
  by rewrite mulrC -ler_pdivlMr // ltW.
have sub := norm_differential_subtract (GN n) (GN l) df dg.
rewrite subr0 in sub.
have close := (@norm_tangent_zero_closure R (E n) (N n) (GN n) S a).1 at0.
have agree x (sx : S x) (_ : A x) : F x-G x=0.
  by rewrite /G; case: pselect=> // _; rewrite subrr.
by have := @norm_differential_vanishing_tangent R (E n) (E l) (N n) (N l) (GN n) (GN l)
  A S _ a L sub close agree; rewrite nil subr0.
Qed.

(** Source for [aer_glued_support_tangent]: blueprint ce:new-typical,
    eq:ce:typical. The approximate tangent lies in the ordinary
    tangent cone of the support by Federer (1969), 3.2.16. *)
Lemma aer_glued_support_tangent (mu : set (X n) -> \bar R) (T : projection_grassmann R n m) :
  is_measure mu -> partial_function_graph (@approximate_tangent_plane R n m mu) a T ->
  forall v, norm_tangent_cone (N n) (measure_support mu) a (set_val T v).
Proof.
move=> mm /approximate_tangent_planeE tangent v.
have zero := @null_set_metric_density_zero R (real_norm_metric_space (GN n)) m mu
  (~` measure_support mu) a mm (allard_support_complement_null mm).
apply: (@measure_approximate_tangent_ordinary R (E n) (N n) (GN n) mu m a
  (measure_support mu) zero).
by rewrite tangent; exists v.
Qed.
End GluedZero.
