(** OpenAI (2026), Lemma 8.2, blueprint in:new-variables.
    The numerator and the denominator of the radial correction. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets functions reals constructive_ereal ereal topology normedtype lra.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerMetric InnerNorm
  Hom HilbertFormCompactness NormDifferentialUP NormClassOneUP FiniteCoordinates
  MetricSubsetBackground RealMetricBackground EuclideanSubmanifoldUP.
From Allard Require Import AllardHomInnerProduct AllardGrassmann AllardVarifolds AllardImageVarifoldMaps.
From Federer1959 Require Import NearestPointContinuity.
From OpenAI2026aer Require Import NearestTube CountIntegral.
From Federer Require Import HomInner HomSpaceTopology InnerNormedTopology NormClassZeroTopology
  FiniteNormEquivalence EuclideanHomOperator NormMetric NormRegularity.
From Allard Require Import AllardFiniteTangentProjector AllardFiniteTangentProjectorClass
  AllardProjectionContinuity.
From OpenAI2026aer Require Import TiltBlock ShapeTrace.

From Federer Require Import InnerProductUP InnerProductLaws TopologicalProductMaps
  NormDifferentialLinear Bilinear.
From OpenAI2026aer Require Import RadialProjection.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory numFieldTopology.Exports numFieldNormedType.Exports.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section RadialContinuity.
Variable R : realType.
Local Notation line := (real_line_metric R).
Variable n : nat.
Local Notation E := (R_n R n).
Local Notation hB := (@euclidean_inner_productP R n).
Local Notation B := (@euclidean_inner_product R n).
Local Notation N := (inner_norm hB).
Local Notation X := (inner_metric_space hB).
Variable m : nat.
Local Notation GB := (grassmann_bundle R n m).
Local Notation pt := (@grassmann_bundle_point R n m).
Variable U : set X.
Local Notation L := (@metric_subset R GB (pt @^-1` U)).
Local Notation inc := (set_val : L -> GB).
Local Notation pos := (fun z : L => pt (inc z)).
Local Notation T := (fun z : L => (set_val (inc z).2 : Hom E E)).
Local Notation G := (projection_grassmann R n m).
Local Notation HN := (inner_metric_space
  (hom_inner_productP hB hB (@coordinate_basisP R n))).

(** Source for [aer_bundle_square]: blueprint in:new-variables,
    eq:in:variables. We square the length before taking the quotient. *)
Lemma aer_bundle_square (Y : L -> X) (cy : continuous Y) :
  continuous (fun z : L => ((N (Y z))^+2 : line)).
Proof.
have norm : continuous (fun q : X => (N q : line)) := norm_continuous.
have sq : continuous (fun t : line => (t^+2 : line)).
  change (continuous (fun t : R^o => t^+2)).
  rewrite (funext (fun x : R^o => expr2 x))=> t0.
  by apply: cvgM; exact: cvg_id.
exact: (continuous_function_composition (continuous_function_composition cy norm) sq).
Qed.

(** Source for [aer_bundle_radial_defect]: blueprint in:new-variables,
    eq:in:variables. The normal component varies continuously with the
    plane and the vector. *)
Lemma aer_bundle_radial_defect (Y : L -> X) (cy : continuous Y) :
  continuous (fun z : L => (aer_radial_defect (inc z).2 (Y z) : line)).
Proof.
have ci : continuous inc := @metric_subset_inclusion_continuous R GB (pt @^-1` U).
have ct : continuous (fun z : L => (T z : HN)).
  apply: (@continuous_function_composition _ GB HN inc (fun z => (set_val z.2 : HN)) ci).
  apply: (@continuous_function_composition GB G HN (fun z => z.2)
    (fun T => (set_val T : HN)) (@grassmann_bundle_plane_continuous R n m)).
  exact: metric_subset_inclusion_continuous.
have pair : continuous (fun z : L => ((T z : HN), Y z)) :=
  topological_pair_continuous ct cy.
have proj : continuous (fun z : L => (T z (Y z) : X)).
  exact (@continuous_function_composition L (HN * X)%type X
    (fun z => ((T z : HN), Y z)) (fun p => (p.1 : Hom E E) p.2) pair
    (@hom_evaluation_continuous R E E _ _ hB hB n _ (@coordinate_basisP R n))).
have diff := inner_metric_continuousB cy proj.
rewrite /aer_radial_defect /aer_tilt_form.
rewrite (funext (fun z : L => esym (inner_norm_sqr hB (Y z - T z (Y z))))).
exact: (aer_bundle_square diff).
Qed.

(** Source for [aer_radial_defect_scale]: blueprint in:new-variables,
    eq:in:variables. Multiplication by the base distance removes the
    singularity of the radial vector. *)
Lemma aer_radial_defect_scale (D : G) (a : R) (y : E) :
  aer_radial_defect D (a *: y) = a^+2*aer_radial_defect D y.
Proof.
rewrite /aer_radial_defect /aer_tilt_form (linZ (hom_linear (set_val D)))
  -scalerBr (inner_scalel hB) (inner_scaler hB).
by rewrite expr2 mulrA.
Qed.

(** Source for [aer_radial_factor_scale]: blueprint in:new-variables,
    eq:in:variables. Include the value one on the central fibre. *)
Lemma aer_radial_factor_scale (D : G) (a : R) (y : E) :
  (a = 0 -> y = 0) ->
  aer_radial_factor D (a *: y) = aer_radial_factor D y.
Proof.
move=> zero; case: (altP (a =P 0))=> a0.
- by rewrite (zero a0) scaler0.
rewrite /aer_radial_factor aer_radial_defect_scale inner_normZ exprMn
  -normrX (ger0_norm (sqr_ge0 _)) invfM mulrACA.
by rewrite divff ?expf_neq0 ?mul1r.
Qed.
End RadialContinuity.
