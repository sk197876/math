(** Federer (1969), 5.2.6, p. 541. The smooth
    limits on concentric inner balls represent the
    same original distributions on their overlaps.
    Every compact test support lies in one inner ball. *)
From mathcomp Require Import all_boot all_order all_algebra reals boolp classical_sets constructive_ereal topology.
From Federer Require Import Hom GrassmannAbbreviations FiniteCoordinates EuclideanInnerProduct FieldCoordinateFunctional
  EuclideanCoordinateMetric EuclideanDistributionMeasureContext EuclideanLebesgueDimensions
  InnerNorm InnerMetric HilbertFormCompactness RealNormUP NormMetric NormDifferentialUP
  NormRegularity NormRegularityLocal NormRegularityLinearMaps NormRegularityOperations
  CoveringFamilyUP SmoothCompactSet SmoothFunctionSupport SmoothTestRepresentation SmoothTestSpaces
  SmoothTestEvaluation Distributions MeasureSubsetIntegral RealSubsetIntegralAgreement RealSubsetIntegralGraph
  SummableRealFunctionUP EllipticScalarRestriction EllipticDensityRestriction
  EllipticDistributionLimitUP EllipticScalarDensityLimit EllipticScalarDistributionUnique
  EllipticInwardBalls.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section EllipticPatchBallDensities.
Variables (R : realType) (m k : nat).
Local Notation X := (R_n R m).
Local Notation Y := (R_n R k).
Local Notation hX := (@euclidean_inner_productP R m).
Local Notation hY := (@euclidean_inner_productP R k).
Local Notation NX := (inner_norm hX).
Local Notation NY := (inner_norm hY).
Local Notation GX := (inner_norm_real_norm hX).
Local Notation GY := (inner_norm_real_norm hY).
Local Notation NS := (fun a : R^o => `|a|).
Local Notation GS := (@scalar_absolute_value_norm R).
Local Notation T := (inner_metric_space hX).
Local Notation XT := (real_norm_metric_space GX).
Local Notation mu := (@euclidean_lebesgue_measure R m).
Local Notation E W hW := (@distribution_smooth_space R X R^o NX NS GX GS W hW).
Local Notation ev W hW := (@distribution_smooth_value R X R^o NX NS GX GS W hW).
Local Notation hE W hW := (@distribution_smooth_laws R X R^o NX NS GX GS W hW).
Local Notation DT W hW := (@distribution_test_space R X R^o NX NS GX GS W hW).
Local Notation DD W hW := (@distribution_space R X R^o NX NS GX GS W hW).
Local Notation tv W hW := (@distribution_test_value R X R^o NX NS GX GS W hW).
Local Notation dv W hW := (@distribution_value R X R^o NX NS GX GS W hW).
Variables (b : T) (rho : R) (r : nat -> R).
Local Notation U := (metric_open_ball b rho).
Local Notation W n := (metric_open_ball b (r n)).
Local Notation hU := (@elliptic_euclidean_ball_interior R m b rho).
Local Notation hW n := (@elliptic_euclidean_ball_interior R m b (r n)).
Hypotheses (hR : 0 < rho) (hr : forall n, r n < rho).
Local Notation hWU n := (fun x (hx : W n x) => lt_trans hx (hr n)).
Variables (A : 'I_k -> DD U hU) (f : nat -> X -> Y).
Local Notation res n j := (@elliptic_restrict_scalar_distribution R m (W n) U (hW n) hU (hWU n) (A j)).

(** Source for [elliptic_patch_inner_ball_densities]:
    the smaller-ball limits in Federer 5.2.6, p. 541,
    give one smooth density on the original ball.
    Uniqueness in 5.2.2 gives agreement on overlaps. *)
Theorem elliptic_patch_inner_ball_densities :
  (forall n l, (n<=l)%N -> r n<=r l) ->
  (forall s, s<rho -> exists n, s<r n) ->
  (forall n, norm_class_all_orders GX GY (W n) (f n)) ->
  (forall n j, @is_elliptic_scalar_distribution_density R m (W n) (hW n)
     (res n j) (fun x => f n x j)) ->
  exists g : X -> Y, norm_class_all_orders GX GY U g /\
    (forall n x, W n x -> g x=f n x) /\
    forall j, @is_elliptic_scalar_distribution_density R m U hU (A j) (fun x => g x j).
Proof.
move=> hMono hCof hF hD.
pose P j := @field_coordinate_functional R k j.
have hP j : norm_bounded_linear NY NS (P j).
  exists 1; split; first exact: ler01.
  move=> y; change (`|y j|<=1*NY y).
  by rewrite mul1r; exact: euclidean_coordinate_norm_bound.
have hClass n j q : norm_class GX GS (W n) (fun x => f n x j) q :=
  @norm_class_postcompose_linear R X Y R^o NX NY NS GX GY GS (W n)
    (f n) (P j) q (hP j) (hF n q).
have hNested n l (hNL : (n<=l)%N) : W n `<=` W l.
  move=> x hx; exact: lt_le_trans hx (hMono n l hNL).
have hSame n l (hNL : (n<=l)%N) x (hx : W n x) : f n x=f l x.
  apply/ffunP=> j.
  have hG := @elliptic_restricted_density_nested R m U (W l) (W n) hU
    (hW l) (hW n) (hWU l) (hNested n l hNL) (hWU n) (A j) (fun x => f l x j) (hD l j).
  have hLocal := @norm_class_open_restriction R X R^o NX NS GX GS
    (W l) (W n) (fun x => f l x j) 0%N (hNested n l hNL) (hW n) (hClass l j 0%N).
  exact: (@elliptic_continuous_scalar_distribution_unique R m (W n) (hW n)
    (res n j) (fun x => f n x j) (fun x => f l x j)
    (@elliptic_scalar_class_zero_continuous R m (W n) _ (norm_class_continuous (hClass n j 0%N)))
    (@elliptic_scalar_class_zero_continuous R m (W n) _ (norm_class_continuous hLocal))
    (hD n j) hG x hx).
have hChoice (x : T) : exists n, U x -> W n x.
  case: (pselect (U x))=> hx.
  - have [n hn] := @hCof (mdist b x) hx; by exists n.
  - exists 0%N; by move=> hy; exfalso; exact: hx hy.
have [index hIndex] := choice hChoice.
pose g x := f (index x) x.
have hAgree n x (hx : W n x) : g x=f n x.
  have hPoint := hIndex x (hWU n x hx).
  pose l := maxn (index x) n.
  have h1 := hSame (index x) l (leq_maxl _ _) x hPoint.
  have h2 := hSame n l (leq_maxr _ _) x hx.
  exact: (eq_trans h1 (esym h2)).
have hSmooth : norm_class_all_orders GX GY U g.
  move=> q; apply: norm_class_local_representatives=> x hx.
  exists (W (index x)), (f (index x)); split; first exact: (hIndex x hx).
  split; first exact: (hWU (index x)).
  split; first exact: (hF (index x) q).
  by move=> y hy; symmetry; exact: hAgree (index x) y hy.
exists g; split=> //; split=> // j p.
have [K0 hK0] := smooth_test_support_bound (hE U hU) p.
pose K := smooth_compact_carrier K0.
have hKU : K `<=` U := smooth_compact_in_domain K0.
have hKN : @compact XT K := smooth_compact_is_compact K0.
have hKT := continuous_compact (continuous_subspaceT (@euclidean_distribution_norm_to_inner R m)) hKN.
change (@compact T ((fun x : XT => (x:T)) @` K)) in hKT.
rewrite image_id in hKT.
have [s [hs [hsR hKS]]] := @elliptic_compact_inward_ball R T b rho K hR hKT hKU.
have [n hn] := @hCof s hsR.
have hKW x (hx : K x) : W n x := lt_trans (hKS x hx) hn.
pose Kn := @Build_smooth_compact_set R X NX GX (W n) K hKW hKN.
have hOff x : ~ K x -> tv U hU p x=0 :=
  ((smooth_function_compact_support_iff (hE U hU) K0 (smooth_test_inclusion (hE U hU) p)).1 hK0 x).
have hPr : norm_class_all_orders GX GS (W n) (tv U hU p).
  move=> q; exact: (@norm_class_open_restriction R X R^o NX NS GX GS U (W n)
    (tv U hU p) q (hWU n) (hW n) (smooth_test_value_smooth (hE U hU) p q)).
have [pn hPn] := @smooth_test_represents_compact_function R X R^o NX NS GX GS (W n)
  (E (W n) (hW n)) (ev (W n) (hW n)) (hE (W n) (hW n)) Kn (tv U hU p) hPr hOff.
pose pnU := @elliptic_extend_scalar_test R m (W n) U (hW n) hU (hWU n) pn.
have hVals := @elliptic_extend_scalar_test_values R m (W n) U (hW n) hU (hWU n) pn.
have hOffW x : ~ W n x -> tv U hU p x=0 by move=> hx; exact: hOff x (fun h => hx (hKW x h)).
have hPU : pnU=p.
  apply: (smooth_test_values_extensional (hE U hU))=> x hx.
  change (tv U hU pnU x=tv U hU p x).
  rewrite /pnU hVals; case: (pselect (W n x))=> hxW; first exact: hPn x hxW.
  rewrite (@hOffW x hxW).
  exact: (@smooth_test_value_outside R X R^o NX NS GX GS (W n)
    (E (W n) (hW n)) (ev (W n) (hW n)) (hE (W n) (hW n)) pn x hxW).
rewrite /pnU in hPU.
have hI := hD n j pn.
change (is_measure_subset_integral mu (W n)
  (real_total_integrand (fun x => f n x j*tv (W n) (hW n) pn x)) (dv (W n) (hW n) (res n j) pn)%:E) in hI.
rewrite (@elliptic_restrict_scalar_distribution_value R m (W n) U (hW n) hU (hWU n) (A j) pn) hPU in hI.
pose w x := g x j*tv U hU p x.
pose a := (dv U hU (A j) p)%:E.
have hEq x (hx : W n x) : f n x j*tv (W n) (hW n) pn x=w x.
  rewrite /w (hAgree n x hx); congr (_*_).
  exact: hPn x hx.
have hSub := @real_subset_integral_agreement R X mu (W n) _ w a hEq hI.
have hZ x : ~ W n x -> w x=0 by move=> hx; rewrite /w hOffW // mulr0.
have hWhole := (@real_subset_integral_total R X mu (W n) w w a (fun _ _ => erefl _) hZ).1 hSub.
exact: (@real_subset_integral_total R X mu U w w a
  (fun _ _ => erefl _) (fun x hx => hZ x (fun h => hx (hWU n x h)))).2 hWhole.
Qed.
End EllipticPatchBallDensities.
