(** OpenAI (2026), Proposition 7.3. The estimates for the comparison graph in physical coordinates *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets functions reals constructive_ereal ereal topology normedtype ring lra.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct Hom
  InnerNorm InnerMetric MetricClosedBalls MetricSubsetBackground MetricDensities
  EuclideanBallVolume MeasureSupport MeasureAlmostUP MeasureAlmostBasic
  MeasureApproximateTangentUP PartialFunctionUP.
From Allard Require Import AllardGrassmann AllardVarifolds AllardLocalVarifolds
  AllardLocalIntegralDensity AllardLocalFirstVariation AllardCompactnessStatement AllardRectifiableVarifolds.
From Menne2010 Require Import ApproximationStatement.
From MK2 Require Import Section8LemmaSetting ComparisonAdaptedProjections.
From OpenAI2026aer Require Import TypicalPoints InitialCylinder LocalMassControl.

From Menne2012 Require Import ProjectionPairGeometry.
From OpenAI2026aer Require Import TypicalCylinder InitialInfluence InwardFailedEntries.
From Federer Require Import HilbertFormCompactness InnerConvex HomInner FiniteCoordinates
  NormDifferentialUP NormRegularity EuclideanRectangularAdjoint
  EuclideanSubmanifoldUP CriticalManifoldClassLaws.
From OpenAI2026aer Require Import GluedInitial GluedGraphCoordinates GluedGraphTangent
  TangentTensor MeanField RelativeDerivative FailureTent InwardSignedCentre RegularityStatement.
From Federer Require Import CoveringFamilyUP RealNormUP.
From Federer Require Import InnerNormedTopology.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section GluedOutput.
Variables (R : realType) (m l : nat).
Local Notation n := (m+l)%N.
Local Notation IP d := (@euclidean_inner_productP R d).
Local Notation X d := (inner_metric_space (IP d)).
Local Notation E d := (R_n R d).
Local Notation N d := (inner_norm (IP d)).
Local Notation GN d := (inner_norm_real_norm (IP d)).
Local Notation G := (projection_grassmann R n m).
Variables (T : G) (p : Hom (E n) (E m)) (q : Hom (E n) (E l)) (a : X n).
Local Notation horizontal := (fun z : X n => (p (z-a) : X m)).
Local Notation vertical := (fun z : X n => (q (z-a) : X l)).
Local Notation GB := (grassmann_bundle R n m).
Local Notation pi := (@grassmann_bundle_point R n m).
Variable U : set (X n).
Variable V : set (@metric_subset R GB (pi @^-1` U)) -> \bar R.
Local Notation mu := (@local_varifold_weight R n m U V).
Local Notation variation := (@allard_local_total_first_variation R n m U V).
Local Notation graph := (@aer_glued_graph R m l p q a).
Local Notation H := (Hom (E n) (E n)).
Local Notation J := (Hom (E n) H).
Local Notation HN := (inner_metric_space (hom_inner_productP (IP n) (IP n)
  (@coordinate_basisP R n))).
Local Notation mean := (@aer_mean_field R n).
Local Notation dn := (@aer_normal_derivative R n m).
Local Notation tensor := (@aer_reference_tensor R n m).
Local Notation der := (@aer_tangential_derivative R n m).
Local Notation ball r := (@metric_open_ball R (X n) a r).
Variables (Q h : nat).
Local Notation bad r := (@aer_cylinder R m l a p q r `\` @aer_density_stratum R n m U V Q).
Local Notation pairs r := (@aer_inward_failed_pairs R n m U V T horizontal (bad r)).
Local Notation start := (@aer_glued_cylinder R m l U V a Q p q).


(** Source for [aer_glued_curvature]: blueprint ce:center,
    eq:ce:geometry. The tent is evaluated in the original
    horizontal coordinates. Use an arbitrary representative
    of the derivative of the mean curvature. *)
Definition aer_glued_curvature (F : set (X m * R)) (j : nat) (C : R) (S : set (X n)) :=
  forall (Xi : E n -> J) (D : E n -> H), tensor S Xi -> der S (mean Xi) D ->
    forall y, S y -> N n (mean Xi y) + `|(dn S D y : HN)| <=
      C*(aer_tent F (horizontal y))^+(2*j-4)%N.

(** Source for [aer_glued_comparison]: blueprint ce:center,
    eq:ce:geometry. The vertical error is kept on the support of
    the original varifold. Two orders of differentiability are
    reserved for the change to geodesic coordinates. *)
Definition aer_glued_comparison (F : set (X m * R)) (j : nat) :=
  exists (A : set (X m)) (f : E m -> E l) (C : R),
    [ /\ 0 < C, [ /\ open A, is_inner_convex A & A 0 ],
      [ /\ norm_class (GN m) (GN l) A f h.+2, f 0 = 0 &
        has_norm_differential (N m) (N l) A f 0 0 ],
      (exists e, 0 < e /\ forall x, ball e x -> measure_support mu x ->
        N l (vertical x-f (horizontal x)) <= C*(aer_tent F (horizontal x))^+j) &
      aer_glued_curvature F j C (graph f @` A) ].

(** Source for [aer_glued_construction]: blueprint ce:fit,
    ce:failed and ce:center. The projected charge c is fixed
    before choosing the initial cylinder. The height constants
    and the graph bounds may depend on its radius. *)
Definition aer_glued_construction :=
  exists eps c u : R, [ /\ 0 < eps, 0 < c, 0 < u &
    forall r, 0 < r <= u -> start eps r ->
      exists (j : nat) (a0 b0 M : R) (F : set (X m * R)),
        [ /\ (m+4 <= j)%N, [ /\ 0 < a0 <= 1, 0 < b0 & 0 < M ],
          (forall y ell, F (y,ell) -> N m y+ell <= r),
          pairs r j a0 b0 c M F &
          aer_failure_limits F 2 -> aer_glued_comparison F j ] ].
End GluedOutput.
