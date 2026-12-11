(** Federer (1969), 4.2.2, p. 397: the images h#([0,1] x P) of currents
    P in R^n with spt P contained in {u > 0}, where f and g are
    u admissible and h is the affine homotopy from f to g.  As for
    f#P (AdmissibleDeformationImage.v), P is restricted to the open
    domain W = {u > 0} and the affine chain of 4.1.14 is taken from W
    into the full space R^k.  The map [admissible_chain_image] is total;
    it is zero when the restriction of P to W is not flat, a case never
    used.  We prove linearity, the support inclusion in the segments
    over W cap spt P and hence in a closed ball, the mass bound
      M(h#([0,1] x P)) <= ||P||(|g - f| u^-p)
    for flat P of finite mass, and normality for normal P.  The chain
    has degree 1 + p, the degree returned by the library chain. *)
From mathcomp Require Import all_boot all_order all_algebra boolp functions
  classical_sets reals constructive_ereal topology num_normedtype.
From Federer Require Import Hom RealMetricBackground RealNormUP NormMetric
  NormDifferentialUP InnerNorm HilbertFormCompactness GrassmannAbbreviations
  EuclideanInnerProduct LipschitzUP NormOpenDomainLaws NormClassOneUP
  NormClassZeroTopology NormScalarClassZeroTopology OpenLocalLipschitzCompact
  CurrentAffineWeightContinuity MetricSubsetBackground SmoothCompactSet
  MetricClosedBalls EuclideanNormClosedBalls
  CurrentDomain CurrentSpaces CurrentBoundary CurrentBoundarySupport
  CurrentIntegrationCriterion NormalisedCurrentSealed CurrentMassSealed
  CurrentFiniteMassRepresentation CurrentSliceFlatLength
  NormalCurrentsUP NormalCurrentBoundary FlatCurrentsUP FlatCurrentUnion
  CurrentLocallyFlatBoundary IntegralCurrentInclusions CurrentSupportGeometry
  CurrentOpenRestriction CurrentOpenRestrictionMass CurrentOpenRestrictionNormal
  CurrentOpenRestrictionSupport CurrentOpenRestrictionVariation
  CurrentFlatSupportNeighbourhoodRestriction
  CurrentFlatLipschitzPushforwardSealed CurrentFlatLipschitzPushforwardBasic
  CurrentCompactMajorantApproximationUP
  CurrentLipschitzAffineChainSealed CurrentLipschitzAffineChainMass
  CurrentLipschitzAffineChainSupport CurrentAffineSegmentHull
  CurrentLipschitzAffineHomotopyFormula CurrentAffineChainFullTargetLinear
  CurrentCompactVariationContinuousIntegral
  MeasureIntegralBounds MeasureIntegralUniqueness MeasureIntegralUP
  SummableRealFunctionUP
  AdmissibleDeformationUP AdmissibleDeformationImageMass
  AdmissibleDeformationImage AdmissibleDeformationLimit
  AdmissibleDeformationPushforward.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section AdmissibleDeformationChainImage.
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
Local Notation UT := (current_domain R n Full).
Local Notation C := (fun p => @current_space R h2 n Full hFull p).
Local Notation D := (fun p => @current_space R h2 k FullY hFullY p).
Local Notation MY := (fun p => @CurrentMass.value R h2 k p FullY hFullY).
Variable u : X -> R.
Hypothesis hu : is_admissible_weight u.
Local Notation W := (admissible_domain u).
Local Notation hW := (@admissible_domain_interior R n u hu).
Local Notation hWFull := (fun (x : X) (_ : W x) => I).
Local Notation WT := (current_domain R n W).
Local Notation WC := (fun p => @current_space R h2 n W hW p).
Local Notation sigma := (fun x : X => ((u x)^-1 : R^o)).
Variables f g : X -> Y.
Hypothesis hf : is_admissible_function u f.
Hypothesis hg : is_admissible_function u g.
Local Notation hFLocal := (@admissible_function_local R n k u f hf).
Local Notation hGLocal := (@admissible_function_local R n k u g hg).
Local Notation hFImage := (fun (x : X) (_ : W x) => (I : FullY (f x))).
Local Notation hGImage := (fun (x : X) (_ : W x) => (I : FullY (g x))).
Local Notation S := (fun p (P : C p) =>
  @current_open_restriction R h2 n p W Full hW hFull hWFull P).
Local Notation Chain := (fun p (Q : WC p)
    (hQ : @is_flat_current R h2 n p W hW Q) =>
  @CurrentLipschitzAffineChain.value R h2 n k p W FullY hW hFullY f g
    hFLocal hGLocal Q hQ (fun _ _ _ _ => I)).
Local Notation spt := (fun p (P : C p) =>
  @current_support R h2 n Full hFull p P).
Local Notation sptY := (fun p (P : D p) =>
  @current_support R h2 k FullY hFullY p P).
Local Notation weight := (fun p (x : X) =>
  NY (g x - f x) * admissible_weight_power u p x).

(** Source for [admissible_chain_image]: the image h#([0,1] x P) of
    Federer 4.2.2, p. 397, for P with spt P in {u > 0}, by the affine
    chain of 4.1.14, p. 372, taken on the open set {u > 0}. *)
Definition admissible_chain_image p (P : C p) : D (1 + p) :=
  match pselect (@is_flat_current R h2 n p W hW (S p P)) with
  | left h => Chain p (S p P) h
  | right _ => 0
  end.

(** Source for [admissible_chain_image_value]: the image is the 4.1.14
    affine chain of the restriction to {u > 0}, Federer 4.2.2,
    p. 397. *)
Lemma admissible_chain_image_value p (P : C p)
    (h : @is_flat_current R h2 n p W hW (S p P)) :
  admissible_chain_image P = Chain p (S p P) h.
Proof.
rewrite /admissible_chain_image; case: pselect=> [h'|//].
by rewrite (Prop_irrelevance h' h).
Qed.

(** Source for [admissible_chain_image_sub]: h#([0,1] x (P - Q)) =
    h#([0,1] x P) - h#([0,1] x Q), by the linearity of the affine chain
    of 4.1.14 in full target space (4.1.32, p. 393), used in Federer
    4.2.2, p. 397. *)
Lemma admissible_chain_image_sub p (P Q : C p) :
  @is_flat_current R h2 n p W hW (S p P) ->
  @is_flat_current R h2 n p W hW (S p Q) ->
  admissible_chain_image (P - Q) =
    admissible_chain_image P - admissible_chain_image Q.
Proof.
move=> hP hQ.
have hEq : S p (P - Q) = -1 *: S p Q + S p P.
  by rewrite raddfB scaleN1r addrC.
have hSum : @is_flat_current R h2 n p W hW (-1 *: S p Q + S p P).
  exact: flat_current_linear_combination.
have hPQ : @is_flat_current R h2 n p W hW (S p (P - Q)) by rewrite hEq.
rewrite (admissible_chain_image_value hPQ) (admissible_chain_image_value hP).
rewrite (admissible_chain_image_value hQ).
rewrite (@current_affine_chain_full_congruence R h2 n k p W hW f g hFLocal
  hGLocal _ _ hPQ hSum hEq).
rewrite (@current_affine_chain_full_linear R h2 n k p W hW f g hFLocal
  hGLocal (-1) _ _ hQ hP hSum).
by rewrite scaleN1r; exact: addrC.
Qed.

(** Source for [admissible_chain_image_support]: spt h#([0,1] x P) is
    contained in the union of the segments from f(x) to g(x) over
    x in {u > 0} cap spt P, by 4.1.14, p. 372, used in Federer 4.2.2,
    p. 397. *)
Lemma admissible_chain_image_support p (P : C p)
    (h : @is_flat_current R h2 n p W hW (S p P)) :
  sptY (1 + p)%N (admissible_chain_image P) `<=`
    [set y | exists (t : R) (x : X),
      [/\ 0 <= t <= 1, W x, spt p P x & (1 - t) *: f x + t *: g x = y]].
Proof.
rewrite (admissible_chain_image_value h)=> y.
move=> /current_lipschitz_affine_chain_support [t [x [ht [hx <-]]]].
rewrite (@current_open_restriction_support R h2 n p W Full hW hFull hWFull)
  in hx.
by case: hx=> hxW hxP; exists t, x.
Qed.

(** Source for [admissible_chain_image_ball]: if |f(x)| <= c and
    |g(x)| <= c for x in {u > 0} cap spt P, then h#([0,1] x P) is
    supported in the closed ball of radius c about 0, since
    |(1 - t) f(x) + t g(x)| <= max{|f(x)|, |g(x)|}; Federer 4.2.2,
    pp. 397-398. *)
Lemma admissible_chain_image_ball p (P : C p) (c : R)
    (h : @is_flat_current R h2 n p W hW (S p P)) :
  (forall x, W x -> spt p P x -> NY (f x) <= c /\ NY (g x) <= c) ->
  sptY (1 + p)%N (admissible_chain_image P) `<=`
    metric_closed_ball (0 : YT) c.
Proof.
move=> hc y /(admissible_chain_image_support h) [t [x [ht hxW hxP <-]]].
have [hfc hgc] := hc x hxW hxP.
have /andP [ht0 ht1] := ht.
rewrite /metric_closed_ball /=.
change (NY (0 - ((1 - t) *: f x + t *: g x)) <= c).
rewrite (real_seminorm_subtract hNY.1) subr0.
apply: le_trans (real_seminorm_triangle hNY.1 _ _) _.
rewrite !(real_seminorm_scale hNY.1) (ger0_norm ht0).
rewrite ger0_norm ?subr_ge0 //.
have -> : c = (1 - t) * c + t * c by rewrite mulrBl mul1r subrK.
by apply: lerD; apply: ler_wpM2l; rewrite ?subr_ge0.
Qed.

(** Source for [admissible_chain_weight_continuous]: the weight
    |g - f| u^-p is continuous on {u > 0}, by 4.1.14, p. 372, used in
    Federer 4.2.2, p. 397. *)
Lemma admissible_chain_weight_continuous p :
  continuous (fun x : WT => (weight p (set_val x) : R^o)).
Proof.
have hFClass := @norm_open_local_lipschitz_class_zero R X Y NX NY hNX hNY W f
  hW hFLocal.
have hGClass := @norm_open_local_lipschitz_class_zero R X Y NX NY hNX hNY W g
  hW hGLocal.
exact: (@current_affine_weight_continuous R (metric_subset (W : set XT)) Y NY
  hNY (fun x => f (set_val x)) (fun x => g (set_val x))
  (fun x => sigma (set_val x)) p
  (@norm_class_zero_restriction_continuous R X Y NX NY hNX hNY W f hFClass)
  (@norm_class_zero_restriction_continuous R X Y NX NY hNX hNY W g hGClass)
  (@norm_class_zero_scalar_restriction_continuous R X NX hNX W sigma
    (admissible_inverse_class_zero hu))).
Qed.

(** Source for [admissible_chain_weight_nonnegative]: the weight
    |g - f| u^-p is nonnegative, Federer 4.2.2, p. 397. *)
Lemma admissible_chain_weight_nonnegative p x : 0 <= weight p x.
Proof.
rewrite mulr_ge0 ?(real_seminorm_nonnegative hNY.1) //.
by rewrite /admissible_weight_power exprn_ge0 // invr_ge0 hu.1.
Qed.

(** Source for [admissible_chain_restricted_mass]: for a flat current
    Z of finite mass on {u > 0}, M(h#([0,1] x Z)) <= ||Z||(|g-f| u^-q),
    by 4.1.14, p. 372, with sigma = 1/u; Federer 4.2.2, p. 397. *)
Lemma admissible_chain_restricted_mass q (Z : WC q)
    (hZ : @is_flat_current R h2 n q W hW Z)
    (hZm : (@CurrentMass.value R h2 n q W hW Z < +oo)%E)
    (hZr : @is_integration_representable_current R h2 n q W hW Z)
    (hB : forall t x, 0 <= t <= 1 -> @current_support R h2 n W hW q Z x ->
      FullY ((1 - t) *: f x + t *: g x)) :
  (MY (1 + q)%N (@CurrentLipschitzAffineChain.value R h2 n k q W FullY hW
      hFullY f g hFLocal hGLocal Z hZ hB) <=
    measure_lower_integral (@NormalisedCurrent.measure R h2 n q W hW Z hZr)
      (real_total_integrand (fun x : WT => weight q (set_val x))))%E.
Proof.
exact: ((@current_lipschitz_affine_chain_mass R h2 n k q W FullY hW hFullY
  f g hFImage hGImage hFLocal hGLocal sigma (admissible_inverse_class_zero hu)
  (admissible_function_majorant hf) (admissible_function_majorant hg)
  Z hZ hZm hB).2 hZr).
Qed.

(** Source for [admissible_chain_image_mass_bound]: for a flat current
    P of finite mass with spt P in {u > 0},
    M(h#([0,1] x P)) <= ||P||(|g - f| u^-p), by 4.1.14, p. 372, and the
    transfer of the weighted integral from {u > 0} to R^n; Federer
    4.2.2, p. 397. *)
Lemma admissible_chain_image_mass_bound p (P : C p)
    (hPr : @is_integration_representable_current R h2 n p Full hFull P)
    (hP : @is_flat_current R h2 n p Full hFull P)
    (hMass : (@CurrentMass.value R h2 n p Full hFull P < +oo)%E)
    (hS : spt p P `<=` W) :
  (MY (1 + p)%N (admissible_chain_image P) <=
    measure_upper_integral
      (@NormalisedCurrent.measure R h2 n p Full hFull P hPr)
      (real_total_integrand (fun z : UT => weight p (set_val z))))%E.
Proof.
have hSflat := @admissible_restriction_flat R h2 n u hu p P hP hS.
have hSfin : (@CurrentMass.value R h2 n p W hW (S p P) < +oo)%E.
  exact: le_lt_trans (@current_open_restriction_mass_bound R h2 n p W Full
    hW hFull hWFull P) hMass.
have hSrep := @current_neighbourhood_restriction_representable R h2 n p W Full
  hW hFull hWFull P hPr hS.
rewrite (admissible_chain_image_value hSflat).
apply: le_trans (admissible_chain_restricted_mass hSflat hSfin hSrep _) _.
have [hLower _] := @admissible_neighbourhood_weight_integral R h2 n u hu p P
  hPr hS hSrep (weight p) (@admissible_chain_weight_continuous p)
  (@admissible_chain_weight_nonnegative p).
by rewrite hLower.
Qed.

(** Source for [admissible_chain_restricted_finite]: for a normal
    current Z on {u > 0}, h#([0,1] x Z) has finite mass, since the
    continuous weight |g - f| u^-q is integrable against ||Z||, whose
    support is compact; 4.1.14, p. 372, used in Federer 4.2.2,
    p. 398. *)
Lemma admissible_chain_restricted_finite q (Z : WC q)
    (hN : @is_normal_current R h2 n W hW q Z)
    (hZ : @is_flat_current R h2 n q W hW Z)
    (hB : forall t x, 0 <= t <= 1 -> @current_support R h2 n W hW q Z x ->
      FullY ((1 - t) *: f x + t *: g x)) :
  (MY (1 + q)%N (@CurrentLipschitzAffineChain.value R h2 n k q W FullY hW
    hFullY f g hFLocal hGLocal Z hZ hB) < +oo)%E.
Proof.
have hFin := (normal_current_flat_finite_mass hN).2.
have [c hc] := @current_compact_variation_continuous_integral R h2 n q W hW Z
  hN.1.1 hFin hN.2 (fun x : WT => (weight q (set_val x) : R^o))
  (@admissible_chain_weight_continuous q).
apply: le_lt_trans (admissible_chain_restricted_mass hZ hFin hN.1.1 hB) _.
rewrite -(measure_lower_integral_unique hc.2.2
  (measure_lower_integral_specification _ _)).
exact: ltry.
Qed.

(** Source for [admissible_push_restricted_finite]: the 4.1.14 image of
    a normal current on {u > 0} has finite mass, Federer 4.1.14,
    p. 371, used in 4.2.2, p. 398. *)
Lemma admissible_push_restricted_finite q (e : X -> Y)
    (he : forall x, W x -> FullY (e x))
    (heL : @is_locally_metric_lipschitz R XT YT W e) (Z : WC q)
    (hZ : @is_flat_current R h2 n q W hW Z) :
  @is_normal_current R h2 n W hW q Z ->
  (MY q (@CurrentFlatLipschitzPushforward.value R h2 n k q W FullY hW hFullY
    e he heL Z hZ) < +oo)%E.
Proof.
move=> hN.
exact: (normal_current_flat_finite_mass
  (@current_flat_lipschitz_pushforward_normal R h2 n k q W FullY hW hFullY
    e he heL Z hZ hN)).2.
Qed.

(** Source for [admissible_chain_restricted_boundary]: for a normal
    current Z on {u > 0}, the boundary of h#([0,1] x Z) is
    representable, by the homotopy formulas
    g#Z - f#Z = d h#([0,1] x Z) + h#([0,1] x dZ) (positive degree) and
    g#Z - f#Z = d h#([0,1] x Z) (degree zero) of 4.1.14, p. 372; used in
    Federer 4.2.2, p. 398. *)
Lemma admissible_chain_restricted_boundary q (Z : WC q)
    (hN : @is_normal_current R h2 n W hW q Z)
    (hZ : @is_flat_current R h2 n q W hW Z) :
  @has_representable_current_boundary R h2 k FullY hFullY (1 + q)%N
    (Chain q Z hZ).
Proof.
have hRep : forall j (A B E : D j), A = B + E -> (MY j A < +oo)%E ->
    (MY j E < +oo)%E ->
    @is_integration_representable_current R h2 k j FullY hFullY B.
  move=> j A B E hA hAfin hEfin.
  apply: current_finite_mass_representation.
  have -> : B = A - E by rewrite hA addrK.
  apply: le_lt_trans (admissible_mass_triangle _ _) _.
  by rewrite current_mass_negate lte_add_pinfty.
have hDiff : forall j (A B : D j), (MY j A < +oo)%E -> (MY j B < +oo)%E ->
    (MY j (A - B)%R < +oo)%E.
  move=> j A B hA hB.
  apply: le_lt_trans (admissible_mass_triangle _ _) _.
  by rewrite current_mass_negate lte_add_pinfty.
case: q Z hN hZ=> [|j] Z hN hZ.
- have hFormula := @current_lipschitz_affine_homotopy_zero_formula R h2 n k W
    FullY hW hFullY f g hFImage hGImage hFLocal hGLocal Z hZ
    (fun _ _ _ _ => I).
  change (@is_integration_representable_current R h2 k 0%N FullY hFullY
    (@current_boundary R h2 k 0%N FullY hFullY (Chain 0%N Z hZ))).
  rewrite -hFormula; apply: current_finite_mass_representation.
  by apply: hDiff; exact: admissible_push_restricted_finite.
- have hFormula := @current_lipschitz_affine_homotopy_positive_formula R h2 n k
    W FullY hW hFullY f g hFImage hGImage hFLocal hGLocal j Z hZ
    (fun _ _ _ _ => I).
  change (@is_integration_representable_current R h2 k j.+1 FullY hFullY
    (@current_boundary R h2 k j.+1 FullY hFullY (Chain j.+1 Z hZ))).
  apply: (hRep _ _ _ _ hFormula).
    by apply: hDiff; exact: admissible_push_restricted_finite.
  exact: admissible_chain_restricted_finite (normal_current_boundary hN) _ _.
Qed.

(** Source for [admissible_chain_image_normal]: h#([0,1] x P) is normal
    for normal P with spt P in {u > 0}; Federer 4.2.2, p. 398
    (H_u(f,g)T in N_{m+1}(R^k)), through 4.1.14, p. 372. *)
Lemma admissible_chain_image_normal p (P : C p) :
  @is_normal_current R h2 n Full hFull p P -> spt p P `<=` W ->
  @is_normal_current R h2 k FullY hFullY (1 + p)%N (admissible_chain_image P).
Proof.
move=> hN hS.
have hNW := @current_normal_neighbourhood_restriction R h2 n W Full hW hFull
  hWFull p P hN hS.
have hFlat := (normal_current_flat_finite_mass hNW).1.
have [rho hrho] := admissible_compact_norm_bound hN.2.
have [d1 hd1] := admissible_function_bounded hf rho.
have [d2 hd2] := admissible_function_bounded hg rho.
have hBall : sptY (1 + p)%N (admissible_chain_image P) `<=`
    metric_closed_ball (0 : YT) (Num.max d1 d2).
  apply: (admissible_chain_image_ball hFlat)=> x hxW hxP.
  have hx := hrho x hxP.
  by rewrite !le_max (hd1 x hxW hx) (hd2 x hxW hx) orbT.
pose K := @Build_smooth_compact_set R Y NY hNY FullY
  (metric_closed_ball (0 : YT) (Num.max d1 d2)) (fun _ _ => I)
  (@euclidean_norm_closed_ball_compact R k (0 : YT) (Num.max d1 d2)).
split; last exact: (@current_support_compact_bound R h2 k (1 + p)%N FullY
  hFullY K _ hBall).
rewrite (admissible_chain_image_value hFlat); split.
  apply: current_finite_mass_representation.
  exact: admissible_chain_restricted_finite hNW hFlat _.
exact: admissible_chain_restricted_boundary hNW hFlat.
Qed.
End AdmissibleDeformationChainImage.
