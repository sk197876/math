(** OpenAI (2026), Proposition 7.3. Vanishing of the first jet over the centre *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets functions reals constructive_ereal ereal topology normedtype ring lra.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct Hom Bilinear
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
From Federer Require Import CoveringFamilyUP RealNormUP NormOpenDomainLaws NormClassOneUP
  NormDifferentialLocal NormDifferentialChain NormRegularity NormFiniteLinearBound
  FiniteCoordinates EuclideanRectangularAdjoint.
From Menne2012 Require Import ProjectionPairGeometry.
From MK2 Require Import Section8LemmaSetting DecayComparisonFrame.
From OpenAI2026aer Require Import GluedZero InitialInfluence FailureTent TentGeometry.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section GluedOrigin.
Variables (R : realType) (m l : nat).
Local Notation n := (m+l)%N.
Local Notation IP d := (@euclidean_inner_productP R d).
Local Notation X d := (inner_metric_space (IP d)).
Local Notation E d := (R_n R d).
Local Notation N d := (inner_norm (IP d)).
Local Notation GN d := (inner_norm_real_norm (IP d)).
Local Notation G := (projection_grassmann R n m).
Variables (T : G) (p : Hom (E n) (E m)) (q : Hom (E n) (E l)) (a : X n).
Hypothesis frame : mk2_8_2_projections T p q.
Local Notation j := (euclidean_rectangular_adjoint p).
Local Notation i := (euclidean_rectangular_adjoint q).
Local Notation horizontal := (fun z : X n => (p (z-a) : X m)).
Local Notation vertical := (fun z : X n => (q (z-a) : X l)).
Variables (A : set (X m)) (k : nat) (f : E m -> E l).
Local Notation H := (Hom (E m) (E l)).
Local Notation muTan := (@approximate_tangent_plane R n m).
Local Notation ball r := (@metric_open_ball R (X n) a r).
Local Notation del := (fun x : X n => vertical x-f (horizontal x)).


(** Source for [aer_glued_projection_differential]: blueprint
    ce:new-typical. The affine projection has constant differential. *)
Lemma aer_glued_projection_differential d (P : Hom (E n) (E d)) :
  has_norm_differential (N n) (N d) setT (fun z => P (z-a)) a P.
Proof.
constructor; first exact (norm_full_domain_interior (N n) a).
- exact (@norm_finite_linear_bounded R (E n) (E d) (N n) (N d) (GN n) (GN d)
    n _ (@coordinate_basisP R n) P).
move=> e ep; exists 1; split=> // v _ _.
rewrite [a+v-a]addrAC !subrr add0r (lin0 (hom_linear P)) subr0 subrr
  (real_seminorm_zero (GN d).1).
exact (mulr_ge0 (ltW ep) (inner_norm_nonnegative (IP n) _)).
Qed.

(** Source for [aer_glued_discrepancy_differential]: blueprint
    ce:center, eq:ce:geometry. Work in the ambient space before
    testing the differential on the approximate tangent. *)
Lemma aer_glued_discrepancy_differential (L : H) :
  has_norm_differential (N m) (N l) A f 0 L ->
  exists W, has_norm_differential (N n) (N l) W del a (q-hom_comp L p).
Proof.
move=> df.
have dp := aer_glued_projection_differential p.
have dq := aer_glued_projection_differential q.
have at0 : has_norm_differential (N m) (N l) A f (horizontal a) L.
  by rewrite subrr (lin0 (hom_linear p)).
have comp := norm_differential_chain (GN n) (GN m) (GN l) dp at0.
have restricted := norm_differential_restrict (fun _ _ => I)
  (norm_differential_interior comp) dq.
eexists; exact (norm_differential_subtract (GN n) (GN l) restricted comp).
Qed.

Variables (mu : set (X n) -> \bar R) (F : set (X m * R)) (h : nat) (C : R).
Hypotheses (mm : is_measure mu) (tangent : partial_function_graph (muTan mu) a T)
  (limits : aer_failure_limits F 2) (bound : forall x ell, F (x,ell) -> ell <= 1)
  (hp : (2 <= h)%N) (cp : 0 < C) (zero : A 0)
  (kp : (1 <= k)%N) (cf : norm_class (GN m) (GN l) A f k).

(** Source for [aer_glued_origin]: blueprint ce:center.
    The support discrepancy is quadratic since the tent
    vanishes at the origin. Every horizontal vector belongs to
    the tangent cone of the support. *)
Theorem aer_glued_origin :
  (exists e, 0 < e /\ forall x, ball e x -> measure_support mu x ->
    N l (del x) <= C*(aer_tent F (horizontal x))^+h) ->
  f 0 = 0 /\ has_norm_differential (N m) (N l) A f 0 0.
Proof.
move=> [e [ep high]].
have two : 1 < (2:R) by rewrite ltr1n.
have quad x (bx : ball e x) (sx : measure_support mu x) :
    N l (del x) <= C*(N n (x-a))^+2.
  have le := (menne_projection_contract (mk2_8_2_projections_menne frame) (x-a)).1.
  have bd : N m (horizontal x) <= 1*N n (x-a) by rewrite mul1r.
  by have := aer_tent_quadratic limits bound hp (ltW cp) (high x bx sx) bd;
    rewrite expr1n mulr1.
have [L dl] := (@norm_class_firstP R (E m) (E l) (N m) (N l) (GN m) (GN l) A f).1
  (norm_class_lower kp cf).
have df := norm_class_one_differential dl zero.
have [W diff] := aer_glued_discrepancy_differential df.
have tan := @aer_glued_support_tangent R m l a mu T mm tangent.
have at0 := tan 0; rewrite (lin0 (hom_linear _)) in at0.
have [value nil] := @aer_glued_zero R m l a (measure_support mu) W del _ C cp at0
  diff (ex_intro _ e (conj ep quad)).
rewrite subrr !(lin0 (hom_linear _)) sub0r in value.
have [_ [_ [_ [_ [pj [_ [_ [qj plane]]]]]]]] := mk2_9_2_comparison_frame frame.
have same : L 0 = 0.
  apply: hom_ext=> v.
  have member := tan (j v); rewrite plane hom_compE pj in member.
  have eqn := nil _ member.
  rewrite (linB (hom_eval_linear _)) hom_compE pj qj sub0r in eqn.
  by rewrite hom_zeroE -[L 0 v]opprK eqn oppr0.
split; last by rewrite same in df.
by rewrite -[f 0]opprK value oppr0.
Qed.
End GluedOrigin.
