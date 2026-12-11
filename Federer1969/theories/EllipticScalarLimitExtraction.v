(** Federer (1969), 5.2.2, p. 533. Extract the
    functions and their first differentials, retaining
    both the Hölder and the square-norm bounds. *)
From mathcomp Require Import all_boot all_order all_algebra boolp classical_sets
  reals constructive_ereal topology.
From Federer Require Import Hom GrassmannAbbreviations RealNormUP NormDifferentialUP NormRegularity
  RealMetricBackground EuclideanInnerProduct InnerNorm InnerMetric HilbertFormCompactness
  EuclideanLebesgueDimensions MeasureRestriction MeasurableFunctionUP PartialFunctionBasic
  MetricClosedBalls EuclideanMetricSeparability CompactIntervalGauge Distributions
  EllipticL2 HolderConstant HolderLimit EllipticL2LimitBound
  EllipticCompactFieldLimit EllipticEquicontinuity EllipticModulusMeasurability
  EllipticHolderModulus EllipticDerivativeBallBound EllipticScalarGradient
  EllipticScalarFamilyModulus EllipticScalarValueBound EllipticDistributionLimitUP
  EllipticSimultaneousSubsequence EllipticScalarLimitDifferential.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory numFieldTopology.Exports.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section EllipticScalarLimitExtraction.
Variable R : realType.
Variable m : nat.
Local Notation X := (R_n R m).
Local Notation HX := (@euclidean_inner_productP R m).
Local Notation HG := (@elliptic_scalar_gradient_productP R m).
Local Notation XT := (inner_metric_space HX).
Local Notation HT := (inner_metric_space HG).
Local Notation S := (real_line_metric R).
Local Notation NX := (inner_norm HX).
Local Notation GX := (inner_norm_real_norm HX).
Local Notation GS := (@scalar_absolute_value_norm R).
Local Notation NG := (inner_norm HG).
Variable U : set XT.
Hypothesis hU : forall x, U x -> norm_domain_interior NX U x.
Local Notation DD := (@distribution_space R X R^o _ _ GX GS U hU).
Local Notation mu := (@euclidean_lebesgue_measure R m).
Local Notation nu := (measure_restrict mu U).

(** Source for [elliptic_scalar_limit_extraction]: Federer 5.2.2,
    p. 533, the successive selections and identification of
    the derivative. The square-integral argument respects
    Federer's erratum on the bound gamma squared. *)
Theorem elliptic_scalar_limit_extraction (T : DD) (f : nat -> XT -> S)
    (delta beta gamma : R) :
  0 < delta -> delta <= 1 ->
  (forall i, norm_class GX GS U (f i) 1%N) ->
  (forall i, @is_holder_bound R XT HT U (elliptic_scalar_gradient U (f i)) delta beta) ->
  (forall i, (elliptic_l2_norm nu
    (partial_function_total (fun x : XT => (elliptic_scalar_gradient U (f i) x : HT)))
      <= gamma%:E)%E) ->
  @is_elliptic_scalar_distribution_limit R m U hU T f ->
  exists (s : nat -> nat) (g : XT -> S),
    (forall i, (s i < s i.+1)%N) /\ norm_class GX GS U g 1%N /\
    @is_holder_bound R XT HT U (elliptic_scalar_gradient U g) delta beta /\
    (elliptic_l2_norm nu (partial_function_total (fun x : XT =>
      (elliptic_scalar_gradient U g x : HT))) <= gamma%:E)%E /\
    elliptic_compact_uniform_limit_on U (fun i => f (s i)) g /\
    elliptic_compact_uniform_limit_on U
      (fun i x => (elliptic_scalar_gradient U (f (s i)) x : HT))
      (fun x => (elliptic_scalar_gradient U g x : HT)).
Proof.
move=> hd hd1 hClass hHolder hNorm hDist.
pose F i (x : XT) := (elliptic_scalar_gradient U (f i) x : HT).
have hOpen : open U.
  rewrite openE=> b hb.
  have [r [hr [_ hBU]]] := @elliptic_compact_ball_inside R m U hU b hb.
  apply: (proj2 (metricType_numDomainType.nbhs_mdistP b _)).
  exists r; first exact: hr.
  by move=> x hx; exact: hBU x (ltW hx).
have hFMod := @elliptic_holder_common_modulus R XT HT U F delta beta hd hHolder.
have hm := euclidean_lebesgue_is_measure R m.
have hRegular := euclidean_lebesgue_borel_regular R m.
have hnu := measure_restrict_is_measure hm U.
have hFM i : is_measure_measurable_function nu (partial_function_total (F i)).
  apply: (@elliptic_locally_continuous_measurable R XT HT mu U (F i) hm hRegular hOpen).
  have hModSingle : elliptic_uniform_modulus U (fun _ => F i).
    move=> x hx e he; have [d [hd' hB]] := hFMod x hx e he.
    exists d; split=> // j; exact: hB i.
  apply: (@elliptic_pointwise_limit_continuous R XT HT U (fun _ => F i) (F i)
    hOpen hModSingle).
  by move=> x _; exact: cvg_cst.
have hGamma : 0 <= gamma.
  have h0 := elliptic_l2_norm_nonnegative hnu (hFM 0%N).
  have h := le_trans h0 (hNorm 0%N).
  by move: h; rewrite lee_fin.
have hLocal b : U b -> exists r M : R, 0 < r /\ 0 <= M /\
    metric_closed_ball b r `<=` U /\
    forall i x, metric_closed_ball b r x -> NG (F i x) <= M.
  move=> hb.
  have [r [hr [_ hKU]]] := @elliptic_compact_ball_inside R m U hU b hb.
  have [M [hM hB]] := @elliptic_derivative_ball_bound R m (Hom X R^o)
    _ HG U F b r delta beta gamma hr hd hGamma hKU hHolder hFM hNorm.
  by exists r,M.
have hFCompact b : U b -> exists K : set HT, compact K /\ forall i, K (F i b).
  move=> hb; have [r [M [hr [hM [_ hB]]]]] := hLocal b hb.
  exists [set q : HT | NG q <= M]; split; first exact: elliptic_scalar_gradient_norm_ball_compact.
  move=> i; apply: hB.
  rewrite /metric_closed_ball /= mdistxx; exact: ltW hr.
have hMod := @elliptic_scalar_family_lipschitz_modulus R m U f hClass hLocal.
have hGCompact b : U b -> exists K : set S, compact K /\ forall i, K (f i b).
  move=> hb.
  have [M [hM hB]] := @elliptic_scalar_family_pointwise_bounded R m U hU f T hMod hDist b hb.
  exists `[-M,M]; split.
  - apply: compact_real_interval_compact.
    exists (-M), M; split=> //.
    have hNeg : -M <= 0 by rewrite oppr_le0.
    exact: (le_trans hNeg hM).
  move=> i; rewrite /mkset in_itv /=.
  by move: (hB i); rewrite ler_norml.
have [dense_set [hCount hDense]] := euclidean_metric_separable R m.
have [p hp] := @elliptic_dense_sample R XT U dense_set 0 hOpen hCount hDense.
have [s [g [L [hs [hPoint [hG hL]]]]]] :=
  @elliptic_simultaneous_subsequence R XT S HT U p f F hp hMod hFMod hGCompact hFCompact.
have hModSub : elliptic_uniform_modulus U (fun i => F (s i)).
  move=> x hx e he; have [d [hd' hB]] := hFMod x hx e he.
  exists d; split=> // i; exact: hB.
have hLC := @elliptic_pointwise_limit_continuous R XT HT U (fun i => F (s i)) L
  hOpen hModSub (fun x hx => (hPoint x hx).2).
have [hGClass hGDiff] := @elliptic_scalar_compact_limit_differential R m U hU
  (fun i => f (s i)) (fun i => F (s i)) g L
  (fun i x hx => @elliptic_scalar_family_actual_differential R m U f hClass (s i) x hx)
  (fun x hx => (hPoint x hx).1) hL hLC.
have hFilter : ProperFilter (\oo : set_system nat) by typeclasses eauto.
have hLHolder := @holder_local_uniform_limit_bound R nat XT HT eventually
  hFilter U (fun i => F (s i)) L delta beta (fun i => hHolder (s i)) hL.
have hGLC : elliptic_compact_uniform_limit_on U (fun i => F (s i))
    (fun x => (elliptic_scalar_gradient U g x : HT)).
  move=> K hK hKU e he.
  have [N _ hN] := hL K hK hKU e he.
  exists N=> // i hi x hx.
  rewrite (hGDiff x (hKU x hx)); exact: hN i hi x hx.
have hGLPoint x : U x -> (fun i => F (s i) x) @ \oo -->
    (elliptic_scalar_gradient U g x : HT).
  move=> hx; rewrite hGDiff //; exact: (hPoint x hx).2.
have hGradTop x : U x -> (fun y => (elliptic_scalar_gradient U g y : HT))
    @ nbhs x --> (elliptic_scalar_gradient U g x : HT).
  move=> hx; exact: (@elliptic_pointwise_limit_continuous R XT HT U (fun i => F (s i))
    _ hOpen hModSub hGLPoint x hx).
have hGradM := @elliptic_locally_continuous_measurable R XT HT mu U
  (fun x => elliptic_scalar_gradient U g x) hm hRegular hOpen hGradTop.
have hGradNorm := @elliptic_l2_limit_bound R XT mu (Hom X R^o) _ HG U
  (fun i => F (s i)) (fun x => elliptic_scalar_gradient U g x) gamma
  hm (fun i => hFM (s i)) hGradM hGLPoint (fun i => hNorm (s i)).
exists s,g; split=> //; split=> //; split; last by split=> //; split.
split; first exact: hLHolder.1.
move=> x y hx hy; by rewrite (hGDiff x hx) (hGDiff y hy); exact: hLHolder.2.
Qed.
End EllipticScalarLimitExtraction.
