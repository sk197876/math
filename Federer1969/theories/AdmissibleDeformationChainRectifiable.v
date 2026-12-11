(** Federer (1969), 4.2.2, p. 398: "If T is rectifiable, so are f_{#u}T
    and H_u(f,g)T", the part concerning H_u(f,g)T, conditional on
    [current_time_product_rectifiable_law] ([0,1] x Q is rectifiable for
    rectifiable Q, see AdmissibleDeformationChainRectifiableReduction.v).
    For r > 0 the current T restricted to U_r is rectifiable, its
    restriction to {u > 0} is rectifiable (4.1.29, p. 386), and the
    affine chain h#([0,1] x (T restricted to U_r)) of 4.1.14, p. 372, is
    rectifiable by the reduction.  These chains lie in a fixed closed
    ball; for a compact K' whose interior contains that ball they belong
    to R_{m+1,K'}(R^k), and their mass limit H_u(f,g)T belongs to
    R_{m+1,K'}(R^k) because this class is mass closed (4.1.24, p. 382).
    The theorems here carry the hypothesis
    [current_time_product_rectifiable_law], which Federer uses without
    comment; it is proved in
    AdmissibleDeformationIntervalProductRectifiable.v and discharged in
    AdmissibleDeformationChainRectifiableFull.v. *)
From mathcomp Require Import all_boot all_order all_algebra boolp functions
  classical_sets reals constructive_ereal topology num_normedtype.
From Federer Require Import Hom RealMetricBackground RealNormUP NormMetric
  NormDifferentialUP InnerNorm HilbertFormCompactness GrassmannAbbreviations
  FiniteCoordinates EuclideanInnerProduct NormOpenDomainLaws SmoothCompactSet
  SmoothCompactNeighbourhoods MetricClosedBalls EuclideanNormClosedBalls
  CurrentDomain CurrentSpaces CurrentIntegrationCriterion
  NormalisedCurrentSealed CurrentMassSealed NormalCurrentsUP FlatCurrentsUP
  CurrentMeasurableRestriction CurrentSlicesUP CurrentOpenRestriction
  CurrentLipschitzAffineChainSealed IntegralCurrentClassesUP
  RectifiableCurrentApproximationUP RectifiableCurrentOpenNeighbourhood
  RectifiableCurrentMassClosed
  AdmissibleDeformationUP AdmissibleDeformationImageMass
  AdmissibleDeformationImage AdmissibleDeformationLimit
  AdmissibleDeformationSuperlevel AdmissibleDeformationPushforward
  AdmissibleDeformationChainImage AdmissibleDeformationChainLimit
  AdmissibleDeformationChainValue AdmissibleDeformationRectifiableIndex
  AdmissibleDeformationRectifiable
  AdmissibleDeformationChainRectifiableReduction.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section AdmissibleDeformationChainRectifiable.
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
Variable u : X -> R.
Hypothesis hu : is_admissible_weight u.
Local Notation W := (admissible_domain u).
Local Notation hW := (@admissible_domain_interior R n u hu).
Local Notation hWFull := (fun (x : X) (_ : W x) => I).
Local Notation hc := (@admissible_weight_continuous R n u hu).
Variables f g : X -> Y.
Hypothesis hf : is_admissible_function u f.
Hypothesis hg : is_admissible_function u g.
Local Notation chain := (@admissible_chain_image R h2 n k u hu f g hf hg).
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
Local Notation S P :=
  (@current_open_restriction R h2 n m W Full hW hFull hWFull P).
Local Notation sptX := (@current_support R h2 n Full hFull m).
Local Notation sptY := (@current_support R h2 k FullY hFullY (1 + m)%N).
Hypothesis hLaw : current_time_product_rectifiable_law h2 n.
Hypothesis hRect : @is_rectifiable_current R h2 n Full hFull m T.

(** Source for [admissible_superlevel_open_rectifiable]: for r > 0 the
    restriction to {u > 0} of T restricted to U_r is rectifiable, by
    4.1.28(2), p. 384, and 4.1.29, p. 386; supporting Federer 4.2.2,
    p. 398. *)
Lemma admissible_superlevel_open_rectifiable r : 0 < r ->
  @is_rectifiable_current R h2 n W hW m (S (Tr r)).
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
    (admissible_superlevel_rectifiable hu hT hRect r) hE).
have hKW : smooth_compact_carrier E1 `<=` W := smooth_compact_in_domain E.
by eexists; exact: (@rectifiable_current_open_neighbourhood R h2 n m Full W
  hFull hW hWFull E1 hKW (Tr r) hE1).
Qed.

(** Source for [admissible_superlevel_chain_rectifiable]: for r > 0 the
    chain h#([0,1] x (T restricted to U_r)) of Federer 4.2.2, p. 397, is
    rectifiable, given [current_time_product_rectifiable_law]; supporting
    Federer 4.2.2, p. 398. *)
Lemma admissible_superlevel_chain_rectifiable r : 0 < r ->
  @is_rectifiable_current R h2 k FullY hFullY (1 + m)%N (chain (Tr r)).
Proof.
move=> hr.
have hFlat := @admissible_superlevel_image_flat R h2 n u hu m T hT r hr.
rewrite (admissible_chain_image_value hf hg hFlat).
exact: (@current_lipschitz_affine_chain_rectifiable R h2 n k W FullY hW
  hFullY f g (admissible_function_local hf) (admissible_function_local hg) m
  (S (Tr r)) hFlat (fun _ _ _ _ => I) hLaw
  (admissible_superlevel_open_rectifiable hr)).
Qed.

(** Source for [admissible_degree_deformation_chain_rectifiable_from_product]:
    if T is rectifiable, so is H_u(f,g)T, Federer 4.2.2, p. 398, given
    [current_time_product_rectifiable_law]. *)
Theorem admissible_degree_deformation_chain_rectifiable_from_product :
  @is_rectifiable_current R h2 k FullY hFullY (1 + m)%N
    (admissible_degree_deformation_chain hu hf hg hT).
Proof.
have [c hcBall] := admissible_chain_ball hf hg hT.
pose K0 := @Build_smooth_compact_set R Y NY hNY FullY
  (metric_closed_ball (0 : YT) c) (fun _ _ => I)
  (@euclidean_norm_closed_ball_compact R k (0 : YT) c).
have [K hK] := @smooth_compact_neighbourhood_exists R Y NY hNY k
  (@coordinate_basis R k) (@coordinate_basisP R k) FullY hFullY K0.
exists K; apply: rectifiable_current_mass_closed=> e he.
have [hLimit _ _] := admissible_degree_deformation_chain_limit hu hf hg hT.
have he2 : 0 < e / 2 by rewrite divr_gt0 ?ltr0n.
have [d [hd hNear]] := hLimit _ he2.
have hd2 : 0 < d / 2 by rewrite divr_gt0 ?ltr0n.
have hdd : d / 2 < d by rewrite ltr_pdivrMr ?ltr0n // ltr_pMr ?ltr1n.
exists (chain (Tr (d / 2))); split.
  apply: (rectifiable_current_interior_index
    (admissible_superlevel_chain_rectifiable hd2))=> y hy.
  apply: hK.
  have hFlat := @admissible_superlevel_image_flat R h2 n u hu m T hT _ hd2.
  apply: (admissible_chain_image_ball hFlat _ hy)=> x hxW hxT.
  exact: hcBall hxW (current_measurable_restriction_support_subset hxT).
apply: le_lt_trans (hNear _ hd2 hdd) _.
by rewrite lte_fin ltr_pdivrMr ?ltr0n // ltr_pMr ?ltr1n.
Qed.

End AdmissibleDeformationChainRectifiable.

Section AdmissibleDeformationChainRectifiableCurrent.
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
Variables f g : X -> Y.
Hypothesis hf : is_admissible_function u f.
Hypothesis hg : is_admissible_function u g.
Variable m : nat.
Variable T : @current_space R h2 n Full hFull m.
Hypothesis hA : is_admissible_current u T.

(** Source for [admissible_deformation_chain_rectifiable_from_product]:
    if the u admissible current T is rectifiable, so is H_u(f,g)T,
    Federer 4.2.2, p. 398, given
    [current_time_product_rectifiable_law]. *)
Theorem admissible_deformation_chain_rectifiable_from_product :
  current_time_product_rectifiable_law h2 n ->
  @is_rectifiable_current R h2 n Full hFull m T ->
  @is_rectifiable_current R h2 k FullY hFullY (1 + m)%N
    (admissible_deformation_chain hu hf hg hA).
Proof. exact: admissible_degree_deformation_chain_rectifiable_from_product. Qed.
End AdmissibleDeformationChainRectifiableCurrent.
