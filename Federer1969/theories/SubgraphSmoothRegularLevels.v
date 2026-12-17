(** Federer (1969), 4.5.9(31), pp. 504–505. The positive
    regular levels are conull in the isoperimetric argument.
    The critical-value estimate is 3.4.3, pp. 316–317, with
    rank zero and differentiability order equal to the source dimension. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp
  classical_sets reals constructive_ereal topology.
From Federer Require Import Hom Bilinear RealNormUP NormMetric NormDifferentialUP InnerNorm InnerMetric
  HilbertFormCompactness GrassmannAbbreviations EuclideanInnerProduct NormOpenDomainLaws
  NormRegularity NormClassOneUP FiniteCoordinates EuclideanOneCoordinate EuclideanScalarCoordinateMaps
  EuclideanLebesgueDimensions EuclideanHausdorffLebesgue EuclideanOneNormDifferential
  InnerOwnNormTopology ScalarEuclideanApproximateLimits LebesgueScalarMeasure
  LinearRankUP CriticalRankDegreeComparison CriticalValueUpperTheorem
  RealHausdorffMeasure HausdorffMeasure MeasureUP MeasureBasic MeasureAlmostUP MeasureAlmostBasic.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section SubgraphSmoothRegularLevels.
Variable R : realType.
Variable n : nat.
Hypothesis hn : (0<n)%N.
Local Notation X j := (R_n R j).
Local Notation N j := (inner_norm (@euclidean_inner_productP R j)).
Local Notation hN j := (inner_norm_real_norm (@euclidean_inner_productP R j)).
Local Notation Full := (@setT (X n)).
Local Notation Leb := (@euclidean_lebesgue_measure R 1).
Local Notation L := (@lebesgue_scalar_measure R).
Local Notation p := (@euclidean_one_project R).
Local Notation e := (@euclidean_one_embed R).
Local Notation P := (@euclidean_scalar_coordinate_map R 1 ord0).
Variables (f : X n -> X 1) (D : X n -> Hom (X n) (X 1)).
Hypotheses (hf : norm_class (hN n) (hN 1) Full f n)
  (hD : @is_norm_class_one_field R (X n) (X 1) (N n) (N 1) Full f D).

(** Source for [subgraph_smooth_regular_levels]: the exceptional
    scalar values in the coarea proof of Federer 4.5.9(31), p. 504. *)
Theorem subgraph_smooth_regular_levels : measure_almost_everywhere L
  [set t | forall x, f x=e t -> forall z, exists v, D x v=z].
Proof.
pose A := [set x : X n | forall v, D x v=0].
have hRank x : A x -> exists M : Hom (X n) (X 1),
    has_norm_differential (N n) (N 1) Full f x M /\
    exists j, has_linear_rank M j /\ (j<=0)%N.
  move=> hx; exists (D x); split.
    exact: (@norm_class_one_differential R (X n) (X 1) (N n) (N 1) Full f D hD x Logic.I).
  exists 0%N; split; last exact: leqnn.
  exact: (linear_rank_zeroP (D x)).2 hx.
have hDegree := @critical_rank_degree_nonnegative R n 0 n hn.
have hNull := @federer_3_4_3 R n 0 n (X 1) (N 1) (hN 1) Full A f hDegree hn hn
  (fun x _ => @norm_full_domain_interior R (X n) (N n) x) (subsetT A) hf hRank.
have hnR : (n%:R:R) != 0 by rewrite pnatr_eq0 -lt0n.
have eD : (0%:R + (n-0)%:R/n%:R:R) = (1%N)%:R.
  by rewrite subn0 add0r (divff hnR).
have hNulL : Leb (f @` A)=0%E.
  move: hNull; move: hDegree; rewrite eD=> hDegree.
  rewrite real_hausdorff_measure_natural inner_own_norm_hausdorff.
  by rewrite (euclidean_hausdorff_spherical_lebesgue (f @` A)).1.
rewrite (euclidean_one_embed_measure_preimage (f @` A)) in hNulL.
rewrite /measure_almost_everywhere.
apply: (@measure_null_subset R R L (@lebesgue_scalar_is_measure R) _ _ _ hNulL)=> t ht.
apply: contrapT=> hNot; apply: ht=> x hx z.
have hNonzero : exists v, D x v != 0.
  apply: contrapT=> hnD; apply: hNot; exists x; last exact hx.
  move=> v; apply/eqP.
  apply/negP=> hv; apply: hnD.
  exists v; exact/negP.
have [v hv] := hNonzero.
have he0 : p (0 : X 1) = 0 by rewrite /euclidean_one_project ffunE.
have hp0 : p (D x v) != 0.
  apply/eqP=> h;
  have hv0 : D x v = (0 : X 1).
    apply: (can_inj (@euclidean_one_projectK R)).
    exact: (etrans h (esym he0)).
  by rewrite hv0 eqxx in hv.
exists ((p z/p (D x v))*:v).
apply: (can_inj (@euclidean_one_projectK R)).
rewrite (linZ (hom_linear (D x))).
pose P := @euclidean_scalar_coordinate_map R 1 ord0.
change (P ((p z / p (D x v)) *: D x v) = p z).
rewrite (linZ (hom_linear P)).
change (p z / p (D x v) * p (D x v) = p z).
by rewrite divfK.
Qed.
End SubgraphSmoothRegularLevels.
