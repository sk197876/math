(** Federer (1969), 4.1.11, p. 366, and 4.1.12, p. 369, for the
    interval product [0,1] x T of 4.1.14, p. 371.  For a globally
    smooth map g with g(W) contained in V, the smooth image of
    [0,1] x T under 1_R x g is [0,1] x g#T (4.1.11, p. 366, with
    4.1.10, p. 364, for the identity factor).  If g_i#T converges to
    Q in a flat norm F_E, then [0,1] x g_i#T converges to [0,1] x Q
    in F_([0,1] x E), by F([0,1] x S) <= N([0,1]) F(S) (4.1.12,
    p. 369). *)
From mathcomp Require Import all_boot all_order all_algebra boolp functions
  classical_sets reals constructive_ereal topology lra.
From Federer Require Import Hom Bilinear RealNormUP NormMetric
  NormDifferentialUP NormOpenDomainLaws NormRegularity InnerNorm
  HilbertFormCompactness GrassmannAbbreviations EuclideanInnerProduct
  EuclideanOneCoordinate EuclideanCartesianMap SmoothCompactSet
  CurrentSpaces CurrentProperSupport CurrentCompactMapProper
  CurrentPushforwardSealed CurrentPushforwardDataIndependence
  CurrentCompactPushforwardAlgebra CurrentElementaryPushforwards
  CurrentOpenIdentitySmooth CurrentCartesianDomain CurrentCartesianMapClass
  CurrentCartesianProductSealed CurrentCartesianCompact
  CurrentCartesianCompactCurrents CurrentCartesianProductPushforward
  CurrentCartesianProductBilinear CurrentHomotopyUP CurrentHomotopyGeometry
  CurrentHomotopyDomain CurrentHomotopyTimeSegment OrientedSegmentNormal
  ScalarCurrentIntervalCompact CurrentFlatTimeCylinder NormalCurrentsUP
  CurrentNormalMass NormalCurrentFiniteMass CurrentFlatNorm
  CurrentFlatDualSeminormSealed CurrentFlatDualSeminormBasic
  CurrentFlatCartesianFiniteUpper CurrentFlatSequenceLimitUP.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section TimeProductSmooth.
Variable R : realType.
Hypothesis h2 : (1 + 1 : R) != 0.
Variable A : set R.
Hypothesis hA : @is_homotopy_parameter_interval R A.
Variables n nu p : nat.
Local Notation X := (R_n R n).
Local Notation Y := (R_n R nu).
Local Notation Line := (R_n R 1%N).
Local Notation NX := (inner_norm (@euclidean_inner_productP R n)).
Local Notation NY := (inner_norm (@euclidean_inner_productP R nu)).
Local Notation NL := (inner_norm (@euclidean_inner_productP R 1%N)).
Local Notation hNX := (inner_norm_real_norm (@euclidean_inner_productP R n)).
Local Notation hNY :=
  (inner_norm_real_norm (@euclidean_inner_productP R nu)).
Local Notation hNL :=
  (inner_norm_real_norm (@euclidean_inner_productP R 1%N)).
Local Notation hNZ :=
  (inner_norm_real_norm (@euclidean_inner_productP R (1 + n)%N)).
Local Notation NW := (inner_norm (@euclidean_inner_productP R (1 + nu)%N)).
Local Notation hNW :=
  (inner_norm_real_norm (@euclidean_inner_productP R (1 + nu)%N)).
Local Notation AT := (@current_homotopy_time_domain R A).
Local Notation hAT := (@current_homotopy_time_domain_open R A hA).
Local Notation S0 := (@current_homotopy_time_segment R A hA h2).
Variables (W : set X) (V : set Y).
Hypothesis hW : forall x, W x -> norm_domain_interior NX W x.
Hypothesis hV : forall y, V y -> norm_domain_interior NY V y.
Local Notation AW := (@current_homotopy_product_domain R n A W).
Local Notation AV := (@current_homotopy_product_domain R nu A V).
Local Notation hAW := (@current_cartesian_domain_open R 1%N n AT W hAT hW).
Local Notation hAV := (@current_cartesian_domain_open R 1%N nu AT V hAT hV).
Local Notation Time f :=
  (@euclidean_cartesian_map R 1%N n 1%N nu (fun t : Line => t) f).
Local Notation Product T := (@CartesianCurrentProduct.value R h2 1%N n 1%N p
  AT W hAT hW S0 T).
Local Notation ImageProduct Q := (@CartesianCurrentProduct.value R h2 1%N nu
  1%N p AT V hAT hV S0 Q).

(** Source for [current_time_segment_normal]: the oriented segment
    [0,1] is a normal current with compact support, Federer 4.1.8,
    p. 361, and 4.1.9, p. 363. *)
Lemma current_time_segment_normal :
  @is_normal_current R h2 1%N AT hAT 1%N S0.
Proof.
exact: (@oriented_segment_current_normal R h2 1%N AT hAT
  (@euclidean_one_embed R 0) (@euclidean_one_embed R 1)
  (@current_homotopy_time_segment_domain R A hA)).
Qed.

(** Source for [current_time_product_flat_factor_limit]: if
    F_E(Q - u_i) -> 0, then F_([0,1] x E)([0,1] x Q - [0,1] x u_i) -> 0,
    by F([0,1] x S) <= N([0,1]) F(S), Federer 4.1.12, p. 369, and the
    bilinearity of the product, 4.1.8, p. 360. *)
Lemma current_time_product_flat_factor_limit
    (E : smooth_compact_set hNY V) (u : nat -> @current_space R h2 nu V hV p)
    (Q : @current_space R h2 nu V hV p) :
  @is_current_flat_sequence_limit R h2 nu p V hV E u Q ->
  exists E2 : smooth_compact_set hNW AV,
    @is_current_flat_sequence_limit R h2 (1 + nu)%N (1 + p)%N AV hAV E2
      (fun i => ImageProduct (u i)) (ImageProduct Q).
Proof.
move=> hLimit.
pose band := [set t : Line | 0 <= @euclidean_one_project R t <= 1].
have hIn : @euclidean_cartesian_set R 1%N nu band (smooth_compact_carrier E)
    `<=` AV.
  move=> z [ht hy]; split.
  - exact: (@current_homotopy_closed_time_band R A hA _ ht).
  - exact: smooth_compact_in_domain E _ hy.
have hCompact := @current_cartesian_compact R 1%N nu band
  (smooth_compact_carrier E) (@scalar_current_closed_interval_compact R 0 1)
  (smooth_compact_is_compact E).
pose E2 := @Build_smooth_compact_set R (R_n R (1 + nu)%N) NW hNW AV _
  hIn hCompact.
exists E2.
pose KA := @current_closed_time_band_index R A hA.
have hKAB : smooth_compact_carrier E2 = @euclidean_cartesian_set R 1%N nu
    (smooth_compact_carrier KA) (smooth_compact_carrier E) by [].
have hSupport : @current_support R h2 1%N AT hAT 1%N S0 `<=`
    smooth_compact_carrier KA.
  by move=> t ht; exact: (@current_homotopy_time_segment_support R A hA h2
    t ht).
have hNFinite := @normal_current_finite_normal_mass R h2 1%N AT hAT 1%N S0
  current_time_segment_normal.
have hN0 := @current_normal_mass_nonnegative R h2 1%N AT hAT 1%N S0.
have hNumber : @current_normal_mass R h2 1%N AT hAT 1%N S0 \is a fin_num.
  by rewrite (ge0_fin_numE hN0).
pose a := fine (@current_normal_mass R h2 1%N AT hAT 1%N S0).
have hNValue : @current_normal_mass R h2 1%N AT hAT 1%N S0 = a%:E.
  by rewrite /a fineK.
have ha : 0 <= a by move: hN0; rewrite hNValue lee_fin.
move=> epsilon hEpsilon.
have hDenominator : 0 < a + 1 by lra.
pose delta := epsilon / (a + 1).
have hDelta : 0 < delta by rewrite /delta divr_gt0.
have [N hN] := hLimit delta hDelta.
exists N => i hi.
have hApprox := hN i hi.
have hErrorFinite : (@current_flat_norm R h2 nu p V hV E (Q - u i) < +oo)%E.
  exact: lt_trans hApprox (ltry delta).
have [b [hb hBValue]] := @current_flat_dual_finite_value R h2 nu p V hV E
  (@current_value R h2 nu V hV p (Q - u i)) hErrorFinite.
have hFlatValue : @current_flat_norm R h2 nu p V hV E (Q - u i) = b%:E :=
  hBValue.
have hbDelta : b < delta by move: hApprox; rewrite hFlatValue lte_fin.
have hProduct := @current_flat_cartesian_finite_upper R h2 1%N nu AT V
  hAT hV KA E E2 hKAB 1%N p S0 (Q - u i) a b hNValue hFlatValue hSupport.
have hLinear := (@current_cartesian_product_bilinear R h2 1%N nu 1%N p
  AT V hAT hV).2 S0.
rewrite -(linB hLinear).
apply: le_lt_trans hProduct _; rewrite lte_fin.
have hFirst := ler_wpM2l ha (ltW hbDelta).
have hStrict : a * delta < (a + 1) * delta by rewrite (ltr_pM2r hDelta); lra.
have hEndpoint : (a + 1) * delta = epsilon.
  by rewrite /delta mulrC divfK ?gt_eqF.
by rewrite hEndpoint in hStrict; exact: le_lt_trans hFirst hStrict.
Qed.

Variable g : X -> Y.
Hypothesis hg : norm_class_all_orders hNX hNY setT g.
Hypothesis hgImage : forall x, W x -> V (g x).
Hypothesis hgW : norm_class_all_orders hNX hNY W g.
Hypothesis hGImage : forall z, AW z -> AV (Time g z).
Hypothesis hGW : norm_class_all_orders hNZ hNW AW (Time g).
Variable T : @current_space R h2 n W hW p.
Hypothesis hT : @compact (real_norm_metric_space hNX)
  (@current_support R h2 n W hW p T).
Hypothesis hP : @compact (real_norm_metric_space hNZ)
  (@current_support R h2 (1 + n)%N AW hAW (1 + p)%N (Product T)).

(** Source for [current_time_product_approximation_pushforward]:
    (1_R x g)#([0,1] x T) = [0,1] x g#T for a smooth g, Federer
    4.1.11, p. 366 (pushforward of Cartesian products), with
    1_R#[0,1] = [0,1], 4.1.10, p. 364. *)
Lemma current_time_product_approximation_pushforward :
  @current_compact_map_pushforward R h2 (1 + n)%N (1 + nu)%N AW AV hAW hAV
    (Time g) hGImage hGW (1 + p)%N (Product T) hP =
  ImageProduct (@current_compact_map_pushforward R h2 n nu W V hW hV
    g hgImage hgW p T hT).
Proof.
pose hFullTime := fun t (_ : True) => @norm_full_domain_interior R Line NL t.
pose hId := @current_open_identity_smooth R 1%N (fun _ : Line => True)
  hFullTime.
have hS0 := (current_time_segment_normal).2.
have hEq := @current_cartesian_product_pushforward R h2 1%N n 1%N nu
  AT W AT V hAT hW hAT hV (fun t : Line => t) g hId hg
  (fun t ht => ht) hgImage 1%N p S0 T hS0 hT.
rewrite /current_compact_map_pushforward.
apply: eq_trans (eq_trans _ hEq) _.
  exact: current_pushforward_data_independent.
f_equal.
  by apply: current_compact_identity_pushforward.
exact: current_pushforward_data_independent.
Qed.
End TimeProductSmooth.
