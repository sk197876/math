(** Federer (1969), 4.2.2, p. 398: "If T is rectifiable, so are
    f_{#u}T ...".  For r > 0 the current T restricted to U_r is
    rectifiable (restriction to an open set), it lies in R_{m,K}(R^n)
    for a compact K contained in {u > 0}, so its restriction to {u > 0}
    is rectifiable (4.1.29, p. 386) and its image f#(T restricted to U_r)
    under the 4.1.14 pushforward is rectifiable (4.1.24, p. 380).  These
    images lie in a fixed closed ball; for a compact K' whose interior
    contains that ball they belong to R_{m,K'}(R^k), and the mass limit
    f_{#u}T belongs to R_{m,K'}(R^k) because this class is mass closed
    (4.1.24, p. 382).  Federer gives no proof; the restriction step is
    the tacit use of 4.1.28(5) recorded in
    AdmissibleDeformationRectifiableRestriction.v. *)
From mathcomp Require Import all_boot all_order all_algebra boolp functions
  classical_sets reals constructive_ereal topology num_normedtype.
From Federer Require Import Hom RealMetricBackground RealNormUP NormMetric
  NormDifferentialUP InnerNorm HilbertFormCompactness GrassmannAbbreviations
  FiniteCoordinates EuclideanInnerProduct NormOpenDomainLaws SmoothCompactSet
  SmoothCompactNeighbourhoods MetricClosedBalls EuclideanNormClosedBalls
  CurrentDomain CurrentSpaces CurrentIntegrationCriterion
  NormalisedCurrentSealed CurrentMassSealed NormalCurrentsUP FlatCurrentsUP
  CurrentMeasurableRestriction CurrentSlicesUP CurrentOpenRestriction
  CurrentFlatLipschitzPushforwardSealed IntegralCurrentClassesUP
  RectifiableCurrentApproximationUP RectifiableCurrentOpenNeighbourhood
  RectifiableCurrentPushforward RectifiableCurrentMassClosed
  AdmissibleDeformationUP AdmissibleDeformationImageMass
  AdmissibleDeformationImage AdmissibleDeformationLimit
  AdmissibleDeformationSuperlevel AdmissibleDeformationPushforward
  AdmissibleDeformationPushforwardValue AdmissibleDeformationRectifiableIndex.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section AdmissibleDeformationRectifiable.
Variable R : realType.
Hypothesis h2 : (1 + 1 : R) != 0.
Variables n k : nat.
Local Notation X := (R_n R n).
Local Notation Y := (R_n R k).
Local Notation NX := (inner_norm (@euclidean_inner_productP R n)).
Local Notation NY := (inner_norm (@euclidean_inner_productP R k)).
Local Notation hNX := (inner_norm_real_norm (@euclidean_inner_productP R n)).
Local Notation hNY := (inner_norm_real_norm (@euclidean_inner_productP R k)).
Local Notation XT := (real_norm_metric_space hNX).
Local Notation YT := (real_norm_metric_space hNY).
Local Notation Full := (fun _ : X => True).
Local Notation hFull :=
  (fun (x : X) (_ : True) => norm_full_domain_interior NX x).
Local Notation FullY := (fun _ : Y => True).
Local Notation hFullY :=
  (fun (y : Y) (_ : True) => norm_full_domain_interior NY y).
Local Notation C := (fun p => @current_space R h2 n Full hFull p).
Local Notation D := (fun p => @current_space R h2 k FullY hFullY p).
Local Notation MY := (fun p => @CurrentMass.value R h2 k p FullY hFullY).
Variable u : X -> R.
Hypothesis hu : is_admissible_weight u.
Local Notation W := (admissible_domain u).
Local Notation hW := (@admissible_domain_interior R n u hu).
Local Notation hWFull := (fun (x : X) (_ : W x) => I).
Local Notation hc := (@admissible_weight_continuous R n u hu).
Variable f : X -> Y.
Hypothesis hf : is_admissible_function u f.
Local Notation hImage := (fun (x : X) (_ : W x) => (I : FullY (f x))).
Local Notation hLocal := (@admissible_function_local R n k u f hf).
Local Notation image := (@admissible_image R h2 n k u hu f hf).
Variable m : nat.
Variable T : C m.
Hypothesis hT : is_admissible_degree_current u T.
Local Notation U r := (@current_slice_strict_superlevel R n Full u r).
Local Notation hUr r :=
  (@current_slice_strict_superlevel_measurable R h2 n Full hFull u hc m T
    hT.1.1.1 r).
Local Notation Tr r :=
  (@current_measurable_restriction R h2 n m Full hFull T hT.1.1.1 (U r)
    (hUr r)).
Local Notation sptX := (@current_support R h2 n Full hFull m).
Local Notation sptY := (@current_support R h2 k FullY hFullY m).
Hypothesis hRect : @is_rectifiable_current R h2 n Full hFull m T.

(** Source for [admissible_superlevel_rectifiable]: T restricted to
    U_r = {u > r} is rectifiable, by the restriction to an open set;
    supporting Federer 4.2.2, p. 398. *)
Lemma admissible_superlevel_rectifiable r :
  @is_rectifiable_current R h2 n Full hFull m (Tr r).
Proof.
have hO : @open XT [set x | r < u x].
  exact: ((@continuousP XT (real_line_metric R) _).1 hc _ (@open_gt R r)).
exact: (@rectifiable_current_open_restriction R h2 n Full hFull m T hT.1.1.1
  [set x | r < u x] hO (hUr r) hRect).
Qed.

(** Source for [admissible_superlevel_image_rectifiable]: for r > 0 the
    image f#(T restricted to U_r) of Federer 4.2.2, p. 397, is
    rectifiable, by 4.1.29, p. 386, and the Lipschitz images of
    4.1.24, p. 380; supporting Federer 4.2.2, p. 398. *)
Lemma admissible_superlevel_image_rectifiable r : 0 < r ->
  @is_rectifiable_current R h2 k FullY hFullY m (image (Tr r)).
Proof.
move=> hr.
have hSptW := @admissible_superlevel_domain R h2 n m u hu T hT.1 r hr.
have hCompact := @admissible_superlevel_compact_support R h2 n u hu m T
  hT.1 r.
pose J := @Build_smooth_compact_set R X NX hNX W (sptX (Tr r)) hSptW hCompact.
have [E hE] := @smooth_compact_neighbourhood_exists R X NX hNX n
  (@coordinate_basis R n) (@coordinate_basisP R n) W hW J.
pose E1 := @Build_smooth_compact_set R X NX hNX Full
  (smooth_compact_carrier E) (fun _ _ => I) (smooth_compact_is_compact E).
have hE1 : @is_rectifiable_current_supported_in R h2 n m Full hFull E1 (Tr r).
  exact: (@rectifiable_current_interior_index R h2 n Full hFull m E1 (Tr r)
    (admissible_superlevel_rectifiable r) hE).
have hKW : smooth_compact_carrier E1 `<=` W := smooth_compact_in_domain E.
have hPW := @rectifiable_current_open_neighbourhood R h2 n m Full W hFull hW
  hWFull E1 hKW (Tr r) hE1.
have hFlat := @admissible_superlevel_image_flat R h2 n u hu m T hT r hr.
rewrite (admissible_image_value hf hFlat).
eexists; exact: (@rectifiable_current_lipschitz_pushforward R h2 n k m W FullY
  hW hFullY f hImage hLocal _ _ hFlat hPW).
Qed.

(** Source for [admissible_degree_pushforward_rectifiable]: if T is
    rectifiable, so is f_{#u}T, Federer 4.2.2, p. 398. *)
Theorem admissible_degree_pushforward_rectifiable :
  @is_rectifiable_current R h2 k FullY hFullY m
    (admissible_degree_pushforward hu hf hT).
Proof.
have [c hcBall] := admissible_image_ball hf hT.
pose K0 := @Build_smooth_compact_set R Y NY hNY FullY
  (metric_closed_ball (0 : YT) c) (fun _ _ => I)
  (@euclidean_norm_closed_ball_compact R k (0 : YT) c).
have [K hK] := @smooth_compact_neighbourhood_exists R Y NY hNY k
  (@coordinate_basis R k) (@coordinate_basisP R k) FullY hFullY K0.
exists K; apply: rectifiable_current_mass_closed=> e he.
have [hLimit _ _] := @admissible_degree_pushforward_limit R h2 n k u hu f hf m
  T hT.
have he2 : 0 < e / 2 by rewrite divr_gt0 ?ltr0n.
have [d [hd hNear]] := hLimit _ he2.
have hd2 : 0 < d / 2 by rewrite divr_gt0 ?ltr0n.
have hdd : d / 2 < d by rewrite ltr_pdivrMr ?ltr0n // ltr_pMr ?ltr1n.
exists (image (Tr (d / 2))); split.
  apply: (rectifiable_current_interior_index
    (admissible_superlevel_image_rectifiable hd2))=> y hy.
  apply: hK.
  have hFlat := @admissible_superlevel_image_flat R h2 n u hu m T hT _ hd2.
  have [x [hxW hxT] <-] := @admissible_image_support R h2 n k u hu f hf m _
    hFlat y hy.
  have hxT' := current_measurable_restriction_support_subset hxT.
  rewrite /= /metric_closed_ball /=.
  change (NY (0 - f x) <= c).
  rewrite (real_seminorm_subtract hNY.1 0 (f x)) subr0.
  exact: hcBall hxW hxT'.
apply: le_lt_trans (hNear _ hd2 hdd) _.
by rewrite lte_fin ltr_pdivrMr ?ltr0n // ltr_pMr ?ltr1n.
Qed.

End AdmissibleDeformationRectifiable.

Section AdmissibleDeformationRectifiableCurrent.
Variable R : realType.
Hypothesis h2 : (1 + 1 : R) != 0.
Variables n k : nat.
Local Notation X := (R_n R n).
Local Notation Y := (R_n R k).
Local Notation NX := (inner_norm (@euclidean_inner_productP R n)).
Local Notation NY := (inner_norm (@euclidean_inner_productP R k)).
Local Notation Full := (fun _ : X => True).
Local Notation hFull :=
  (fun (x : X) (_ : True) => norm_full_domain_interior NX x).
Local Notation FullY := (fun _ : Y => True).
Local Notation hFullY :=
  (fun (y : Y) (_ : True) => norm_full_domain_interior NY y).
Variable u : X -> R.
Hypothesis hu : is_admissible_weight u.
Variable f : X -> Y.
Hypothesis hf : is_admissible_function u f.
Variable m : nat.
Variable T : @current_space R h2 n Full hFull m.
Hypothesis hA : is_admissible_current u T.

(** Source for [admissible_pushforward_rectifiable]: if the u
    admissible current T is rectifiable, so is f_{#u}T, Federer 4.2.2,
    p. 398. *)
Theorem admissible_pushforward_rectifiable :
  @is_rectifiable_current R h2 n Full hFull m T ->
  @is_rectifiable_current R h2 k FullY hFullY m
    (admissible_pushforward hu hf hA).
Proof. exact: admissible_degree_pushforward_rectifiable. Qed.
End AdmissibleDeformationRectifiableCurrent.
