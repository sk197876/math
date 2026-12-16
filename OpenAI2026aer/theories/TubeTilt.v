(** OpenAI (2026), Lemma 2.3(4), blueprint st:measures.
    Continuity of the tilt on the Grassmann bundle over the tube. *)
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

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory numFieldTopology.Exports numFieldNormedType.Exports.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section TubeTilt.
Variables (R : realType) (n m : nat).
Local Notation hB := (@euclidean_inner_productP R n).
Local Notation E := (R_n R n).
Local Notation X := (inner_metric_space hB).
Local Notation G := (projection_grassmann R n m).
Local Notation GB := (grassmann_bundle R n m).
Local Notation N := (inner_norm hB).
Local Notation pt := (@grassmann_bundle_point R n m).
Local Notation H := (Hom E E).
Local Notation HN := (inner_metric_space
  (hom_inner_productP hB hB (@coordinate_basisP R n))).
Local Notation ON := (@euclidean_operator_norm R n n).
Local Notation GO := (@euclidean_operator_norm_is_norm R n n).
Local Notation GN := (inner_norm_real_norm hB).
Local Notation line := (real_line_metric R).
Variable S : set X.
Local Notation tau := (@allard_finite_tangent_projector R n m S).

(** Source for [aer_tangent_continuous]: blueprint lt:new-projection-field.
    Compose the tangent projector with a continuous map into the
    submanifold. Use the local extensions of Allard (1972), 2.5(1). *)
Lemma aer_tangent_continuous (Y : topologicalType) (f : Y -> X) :
  @is_euclidean_submanifold R n m 2 S -> continuous f ->
  (forall z, S (f z)) -> continuous (fun z => (tau (f z) : HN)).
Proof.
move=> surface cf fs z A ha.
pose a := f z.
have sa : S a := fs z.
have [W [P [wa [smooth agree]]]] :=
  @allard_finite_tangent_projector_class_one R n m S surface a sa.
have [D d] := (@norm_class_firstP R E H N ON GN GO W P).1 smooth.
have cont := norm_class_one_zero d.
have [r hr bound] := proj1 (hom_space_nbhs_operator (tau a : HN) A) ha.
have [s [hs inner]] := (cont a wa).1.
have [t [ht nearP]] := (cont a wa).2 r hr.
have ball : nbhs a [set x : X | mdist a x < Num.min s t].
  apply: (proj2 (metricType_numDomainType.nbhs_mdistP a _)).
  by exists (Num.min s t); first rewrite /= lt_min hs ht.
have pre : nbhs z [set q | mdist a (f q) < Num.min s t] := cf z _ ball.
apply: (filterS _ pre)=> q hq; apply: bound.
have len : N (f q-a) < Num.min s t.
  change (is_true (mdist a (f q) < Num.min s t)) in hq.
  by move: hq; rewrite inner_metric_distanceE -inner_normN opprB.
have /andP [ls lt] : (N (f q-a) < s) && (N (f q-a) < t) by rewrite -lt_min.
have add : a + (f q-a) = f q by rewrite addrC subrK.
have wq := inner _ ls.
have val := nearP _ wq lt.
rewrite add in wq val.
by rewrite (agree _ (fs q) wq).2 (agree _ sa wa).2.
Qed.
Variable U : set X.
Variable k : R.
Local Notation L := (@metric_subset R GB (pt @^-1` U)).
Local Notation inc := (set_val : L -> GB).
Local Notation pos := (fun z : L => pt (inc z)).
Local Notation p := (@federer1959_nearest_point R n (closure S)).
Local Notation F := (fun z : L => p (pos z)).
Hypothesis tube : @aer_nearest_tube R n m S U k.

(** Source for [aer_tube_tilt]: blueprint st:setting, eq:st:Be.
    Measure the tilt with respect to the tangent plane at the
    nearest point. *)
Definition aer_tube_tilt (z : L) :=
  aer_tilt (aer_tangent_plane (aer_tube_manifold tube)
    (@aer_tube_range R n m S U k tube (pos z) (set_valP z))) (inc z).2.

(** Source for [aer_tube_tilt_nonnegative]: blueprint lt:new-tilt,
    item:lt:tilt:e. *)
Lemma aer_tube_tilt_nonnegative z : 0 <= aer_tube_tilt z.
Proof. by rewrite /aer_tube_tilt aer_tilt_distance divr_ge0 ?sqr_ge0 ?ler0n. Qed.

(** Source for [aer_tube_tilt_continuous]: blueprint st:measures,
    following eq:st:measures. Use half the square of the distance
    of the two projections for the Hilbert–Schmidt norm. *)
Theorem aer_tube_tilt_continuous : continuous (fun z => (aer_tube_tilt z : line)).
Proof.
have [D smooth] := (@norm_class_firstP R E E N N GN GN U p).1 (aer_nearest_class_one tube).1.
have cf := @aer_projected_continuous R n m U p D smooth.
have cs : continuous (fun z : L => (tau (F z) : HN)).
  apply: (aer_tangent_continuous (aer_tube_manifold tube) cf)=> z.
  exact: (@aer_tube_range R n m S U k tube (pos z) (set_valP z)).
have ci : continuous inc := @metric_subset_inclusion_continuous R GB (pt @^-1` U).
have ct : continuous (fun z : L => (set_val (inc z).2 : HN)).
  apply: (@continuous_function_composition _ GB HN inc (fun z => (set_val z.2 : HN)) ci).
  apply: (@continuous_function_composition GB G HN (fun z => z.2)
    (fun T => (set_val T : HN)) (@grassmann_bundle_plane_continuous R n m)).
  exact: metric_subset_inclusion_continuous.
have norm : continuous (fun q : HN => (`|q| : line)).
  exact: norm_continuous.
have diff := inner_metric_continuousB cs ct.
have len := continuous_function_composition diff norm.
have square : continuous (fun t : line => (t^+2/2 : line)).
  change (continuous (fun t : R^o => t^+2/2)).
  move=> t; apply: cvgM; last exact: cvg_cst.
  rewrite (funext (fun x : R^o => expr2 x)) expr2.
  by apply: cvgM; exact: cvg_id.
have eqn : (fun z => (aer_tube_tilt z : line)) =
    (fun z : L => ((`|(tau (F z) - set_val (inc z).2 : HN)|)^+2/2 : line)).
  by apply: funext=> z; rewrite /aer_tube_tilt aer_tilt_distance.
rewrite eqn; exact: (continuous_function_composition len square).
Qed.
End TubeTilt.
